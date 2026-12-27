(* BSIM7_4274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96007050997592 ops=21804954 p=12 *)
Lemma bsim_4274_00 : halts (TM_from_str "1RB0RF_1LC1RF_0LD0LB_1RE1LC_0RA---_0RC0RG_1LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21804970). vm_cast_no_check (eq_refl (Some true)). Qed.
