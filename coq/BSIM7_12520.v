(* BSIM7_12520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114935703571550 ops=31099300 p=12 *)
Lemma bsim_12520_00 : halts (TM_from_str "1RB0RA_1LC1RG_1RD0LC_0RE1RF_0LF0RF_1LC0LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31099316). vm_cast_no_check (eq_refl (Some true)). Qed.
