(* BSIM7_11106.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11106) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28731005810630 ops=32743847 p=12 *)
Lemma bsim_11106_00 : halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1LA1LC_1LD1RC_1RG1RF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743863). vm_cast_no_check (eq_refl (Some true)). Qed.
