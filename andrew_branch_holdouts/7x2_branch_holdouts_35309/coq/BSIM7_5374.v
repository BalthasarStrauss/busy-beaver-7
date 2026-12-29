(* BSIM7_5374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140684642 ops=87855179 p=10 *)
Lemma bsim_5374_00 : halts (TM_from_str "1RB1LA_0RC0RE_1RD0RF_1LA---_0LC1LF_1LG1RF_0LB0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855195). vm_cast_no_check (eq_refl (Some true)). Qed.
