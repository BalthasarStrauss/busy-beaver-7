(* BSIM7_7821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35339660649 ops=31644069 p=12 *)
Lemma bsim_7821_00 : halts (TM_from_str "1RB1RG_1RC0RC_1RD0RF_0LD0LE_1LA1LE_---1RG_1LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31644085). vm_cast_no_check (eq_refl (Some true)). Qed.
