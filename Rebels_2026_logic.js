 export const {pathname:address,origin}=new URL(import.meta.url);
 export const location=address.replace(/\/[^/]*$/,"");
 var browser=globalThis.window||(globalThis.constructor.name==="DedicatedWorkerGlobalScope");

 export function* unit(){yield* arguments;};

 export function index(){return Array.from(arguments);};

 export var rank=
 // infer unit from index. 
 describe(deduce(unit.apply.bind(unit,null)),"rank");

 export function yank(index)
{// rank plurality or yield singularity of index. 
 return Array.isArray(index)?index.length-1?rank(index):index[0]:index;
};

 export function undefine(){};

 export function constant(term){return describe(function(){return term;},constant,term);};

 export function add(...terms){return describe(function*(){yield* arguments;yield* terms;},add,...term);};

 export function deduce(unfold)
{// monadic inference. 
 return describe(function(term)
{return promise(term)?term.then(unfold):unfold(term);
},deduce,unfold);
};

 export function induce(fold=unit,unfold=cede)
{// variadic inference with monadic conclusion. 
 let deduction=deduce(unfold);
 let induction=describe(function(...context)
{if(defined(this))
 context.unshift(this);
 return deduction(fold(...context));
},induce,...arguments);
 return this!==undefined?induction(this):induction;
};

 export function reduce(fold)
{// co-induction. 
 return describe(induce(index,fold.apply.bind(fold,null)),reduce,fold);
};

 export function conduce(term)
{// co-reduction. 
 let fold=type(term)==="function"?reduce:add;
 return fold(term);
};

 export function produce(...terms)
{// co-conduction. 
 return terms.map(conduce).reduce(induce);
};

 export var lift=induce(index,rank);

 export var cede=induce(index,yank);

 export function type(term){return typeof term;}

 export function sum(...context)
{// cumulate context values. 
 return context.flat().reduce((sum,value)=>sum+(Number(value)||0),0);
};

 export function extreme(series)
{return ["min","max"].map(key=>Math[key](...[series].flat()));
};

 export function search(term,recursive=false,path=[])
{// traverse scope for entries satisfying a term (condition or path).
 // recursive search includes ranges in recursion domain.
 if(!defined(this))
 return tether(search,...arguments);
 let scope=this;
 if(type(scope)!=="object"||scope===null)
 return [];
 let condition=type(term)==="function";
 if(!condition)
 return type(term)!=="object"?scope[term]:Array.isArray(term)
?[term].flat().reduce((scope,field)=>scope?.[field],scope)
:Object.entries(term).flatMap(([field,term])=>
 [term].flat().flatMap(term=>scope[field]&&search.call(scope[field],term)));
 let [domain,range]=[[],[]];
 for(let field in this)
 [domain,range][term.call(this,[field,this[field]],path)?1:0].push([field,this[field]]);
 if(recursive)
 domain=[domain,range].flat();
 let subrange=domain.flatMap(([field,value])=>Object.entries
(search.call(value,term,recursive,path.concat(field))
).map(([path,value])=>[[field,path].join('/'),value]));
 return Object.fromEntries([range,subrange].flat());
};

 export function prune(term,collapse,limit=[],path=[],trace=[])
{// map entries recursively.
 let scope=this;
 if(type(scope)!=="object")
 return scope;
 let entries=Object.entries(scope);
 if(!entries.length)
 for(let field in scope)
 entries.push([field,scope[field]]);
 entries=entries.flatMap(function([field,source],index,entries)
{let terminal=type(limit)==="number"?path.length===limit:[limit].flat().some(limit=>
[[limit],[Array.isArray(limit)?path:[],field]
].map(limit=>limit.flat().join("/")).reduce(Object.is))
 let value=term.call(scope,[field,source],path,trace);
 let pluck=value!==undefined;
 if(pluck&&(!collapse||terminal))
 return [];
 if(terminal)
 return [[field,value]];
 let graft=pluck&&collapse;
 let range=[...collect(graft?source:value)].map(value=>
 prune.call(value,term,collapse,limit,path.concat(field),trace.concat([scope])));
 return range.flatMap(scope=>graft
?Object.entries(type(scope)==="object"?scope:{})
:[[field,scope]]);
});
 let iterable=//!entries.length||
 Array.isArray(scope)&&(entries.length||array(scope))&&!entries.some(([field],index,entries)=>
 isNaN(field)||[entries[index-1]?.[0],field].map(Number).reduce((past,next)=>next<past));
 if(iterable)
 entries.forEach(function([field],index,entries)
{if(!index)
 // snap first index. 
 return field!=0&&entries.forEach(entry=>entry[0]=Number(entry[0])-entries[0][0]);
 let leap=1-field+Number(entries[index-1]?.[0]);
 if(leap)
 // spread plural indexes. 
 entries.slice(index).forEach((entry)=>entry[0]=Number(entry[0])+leap);
});
 scope=Object.fromEntries(entries);
 return iterable?Object.assign(Array(0),scope):scope;
 // composition for async terms, makes some optimization overdue. 
 return reindex(entries.reduce(function([field,source],index,entries)
{let terminal=type(limit)==="number"?path.length===limit:[limit].flat().some(limit=>
[[limit],[Array.isArray(limit)?path:[],field]
].map(limit=>limit.flat().join("/")).reduce(Object.is));
 let dispensible=!collapse||terminal;
 let value=term.call(scope,[field,source],path);
 let [graft,...scope]=dispensible&&value===undefined
?[[]]
:terminal
?[[[field,value]]]
:collapse&&type(value)===undefined
?[true,source]
:[false,value]
 return [graft,scope.map(scope=>
 prune.call(scope,term,collapse,limit,path.concat(field)))].flat().reduce((graft,range,index,scope)=>
 scope.splice(index).flatMap(scope=>graft?Object.entries(type(scope)==="object"?scope:{})
:[[field,scope]]))
},[]).flat(),scope);
};

 function reindex(entries,scope)
{if((entries.length||array(scope))&&!entries.some(([field],index,entries)=>
 isNaN(field)||[entries[index-1]?.[0],field].map(Number).reduce((past,next)=>
 next<past)))
 return entries.forEach(function([field],index,entries)
{if(!index)
 // snap first index. 
 return field!=0&&entries.forEach(entry=>entry[0]=Number(entry[0])-entries[0][0]);
 let leap=1-field+Number(entries[index-1]?.[0]);
 if(leap)
 // spread plural indexes. 
 entries.slice(index).forEach((entry)=>entry[0]=Number(entry[0])+leap);
}),Object.assign(Array(0),Object.fromEntries(entries));
 return Object.fromEntries(entries);
};

 export function merge(target,source,override=1)
{// unite scopes (assign if path specified to override).
 let assign=Array.isArray(override)||string(override);
 if(assign)
 return [target,...[override].flat(),source].reduce((scope,field,index,route)=>
 route.length-index-1
?scope[field]=route.length-index>2?scope[field]||{}:route[index+1]
:route[0]);
 let Group=[Set,Map].find(group=>target instanceof group);
 if(Group)
 return override?source:new Group([source,target].flatMap(part=>Array.from(part)));
 let extensible=[target,source].every(array);
 if(extensible&&!override)
 return target.concat(source);
 // to merge array domains, pass the source as plain object. 
 let disjunct=[target,source].some((term,index,terms)=>
 term&&type(term)==="object"&&[term,terms[(index+1)%2]].every(term=>term?.constructor?.name!=="Object"));
 let opaque=disjunct||[target,source].some(term=>type(term)!=="object");
 if(opaque)
 return [target,source][Number(Boolean(override))];
 return Object.entries(source).reduce(function(target,[field,next])
{const past=target[field];
 const value=past!==undefined?merge(past,next,override):next;
 if(past===value)
 return target;
 // mutation warning - reduce on an empty target to copy.
 if(value!==undefined)
 return Object.assign(target,{[field]:value});
 delete target[field];
 return array(target)?[target].flat():target;
},target);
};

 export function clone(scope)
{return merge(JSON.parse(JSON.stringify(scope)),scope);
};

 export function extract(fields,exclusive)
{if(!this)return exclusive?extract.call(exclusive,fields):tether(extract,fields);
 fields=type(fields)==="string"?[fields]:fields;
 if(exclusive)
 return prune.call(this,([field,value])=>
 fields.includes(field)?undefined:value,0,0);
 return fields.reduce((term,field)=>
 merge(term,{[field]:this[field]}),{});
};

 export function relevant(scope,term)
{return Object.fromEntries(Object.entries(scope).flatMap(([field,value])=>type(value)!=="string"
?["ends","starts"].some(side=>term[side+"With"](field))?Object.entries(value):[]
:[[field,value]]));
};

 export function debug(...context){debugger;return cede(context);};

 export function exit(fail){throw fail instanceof Error?fail:Error(fail,{reason:fail});};

 export function describe(term,...context)
{// name term after a bound prefix and context in its closure. 
 if(type(term)!=="function")
 throw Error("can't describe "+term);
 let prefix=String(this||"");
 let eponymous=context.shift();
 let name=[prefix,eponymous?.name||eponymous].filter(Boolean).join("");
 let abbreviation=/^([\s\S]{20})[\s\S]*$/;
 let value=context.reduce((value,term,index,{length},left=length-index-1)=>
[value
,type(term)==="number"
?String(term)
:type(term)==="string"
?"\""+term.replace(abbreviation,(...match)=>match[1]+"…").replace(/\n/g,"")+"\""
:type(term)==="function"
?term.name||"function"
:(term?.constructor?.name||term?.constructor?.constructor?.name||type(term))
].join(index?",":"(")+(left?"":")")
,name);
 return Object.defineProperty(term,"name",{value});
};

 export var tests={};
