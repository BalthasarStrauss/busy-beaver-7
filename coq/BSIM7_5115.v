(* BSIM7_5115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=470396132978 ops=24343571 p=7 *)
Lemma bsim_5115_00 : halts (TM_from_str "1RB0RD_1RC1RD_1LA0LC_1RF1LE_0LC---_0RG0RA_0RB0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24343587). vm_cast_no_check (eq_refl (Some true)). Qed.
