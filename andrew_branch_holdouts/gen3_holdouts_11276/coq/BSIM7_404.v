(* BSIM7_404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=449345473078 ops=3220284 p=12 *)
Lemma bsim_404_00 : ~ halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF0LG_1RF0RA_0LA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 3220300). vm_cast_no_check (eq_refl (Some false)). Qed.
