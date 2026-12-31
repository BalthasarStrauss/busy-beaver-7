(* BSIM7_15956.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15956) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51116582627 ops=20531444 p=12 *)
Lemma bsim_15956_00 : halts (TM_from_str "1RB0RB_1LB0LC_1LD1LC_0RE1RE_---1RF_1RA1RG_0RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20531460). vm_cast_no_check (eq_refl (Some true)). Qed.
