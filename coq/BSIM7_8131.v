(* BSIM7_8131.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67236103032234 ops=36209520 p=12 *)
Lemma bsim_8131_00 : halts (TM_from_str "1RB---_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LG_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36209536). vm_cast_no_check (eq_refl (Some true)). Qed.
