(* BSIM7_6030.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6030) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155601206304398 ops=37098529 p=10 *)
Lemma bsim_6030_00 : halts (TM_from_str "1RB1RC_1LA0RA_0LD0RC_1LE1LD_0LB1LF_1RD0LG_1LF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37098545). vm_cast_no_check (eq_refl (Some true)). Qed.
