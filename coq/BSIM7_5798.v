(* BSIM7_5798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41961890931 ops=29618864 p=8 *)
Lemma bsim_5798_00 : halts (TM_from_str "1RB0RG_1RC0RD_1RD0LC_1LE1RF_1LG1LC_1RA0RF_---0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29618880). vm_cast_no_check (eq_refl (Some true)). Qed.
