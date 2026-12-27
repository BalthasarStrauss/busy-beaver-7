(* BSIM7_5082.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5082) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114967411492 ops=21145610 p=6 *)
Lemma bsim_5082_00 : halts (TM_from_str "1RB1RD_1LC0RC_1LF0RA_0LE1RA_0LG0LC_0LA1LE_0LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21145626). vm_cast_no_check (eq_refl (Some true)). Qed.
