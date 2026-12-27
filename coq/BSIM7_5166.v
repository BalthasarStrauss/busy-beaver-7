(* BSIM7_5166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145628659636 ops=30695605 p=12 *)
Lemma bsim_5166_00 : halts (TM_from_str "1RB0LF_0RC0LC_1LD0RG_0RE---_0RB1RF_1LA0LF_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30695621). vm_cast_no_check (eq_refl (Some true)). Qed.
