(* BSIM7_13657.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13657) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39209576280 ops=22293003 p=12 *)
Lemma bsim_13657_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RF_0LE1LD_1RB1LB_0RG0LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22293019). vm_cast_no_check (eq_refl (Some true)). Qed.
