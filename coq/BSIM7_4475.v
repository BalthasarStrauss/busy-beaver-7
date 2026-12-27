(* BSIM7_4475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9764009811660 ops=31244987 p=12 *)
Lemma bsim_4475_00 : halts (TM_from_str "1RB1LA_1LC1LF_0RD0LB_0LF1RE_1RD0RE_0LG0LA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31245003). vm_cast_no_check (eq_refl (Some true)). Qed.
