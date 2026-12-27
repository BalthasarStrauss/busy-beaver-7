(* BSIM7_3561.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158329837982636 ops=33390649 p=12 *)
Lemma bsim_3561_00 : halts (TM_from_str "1RB1LB_1RC0RF_1LD0RA_1LB1LE_1RA1LD_1RG0LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33390665). vm_cast_no_check (eq_refl (Some true)). Qed.
