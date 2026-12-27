(* BSIM7_5037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5037) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112983253580171 ops=30038980 p=12 *)
Lemma bsim_5037_00 : halts (TM_from_str "1RB0LE_1RC0RG_1RD0LB_1LA0RB_0LD1LF_0LC0RE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30038996). vm_cast_no_check (eq_refl (Some true)). Qed.
