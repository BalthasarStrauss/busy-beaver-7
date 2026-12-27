(* BSIM7_5894.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74296313244007 ops=36883736 p=10 *)
Lemma bsim_5894_00 : halts (TM_from_str "1RB0LE_0RC1LD_0RD1RA_1RE0LE_1LF0RG_0LB0LE_0RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36883752). vm_cast_no_check (eq_refl (Some true)). Qed.
