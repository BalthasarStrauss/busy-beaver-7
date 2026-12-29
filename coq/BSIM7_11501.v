(* BSIM7_11501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30108034462649 ops=21841833 p=12 *)
Lemma bsim_11501_00 : halts (TM_from_str "1RB1RG_1RC0LB_1LD0RE_---1LB_0RF1RE_1RG1RD_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21841849). vm_cast_no_check (eq_refl (Some true)). Qed.
