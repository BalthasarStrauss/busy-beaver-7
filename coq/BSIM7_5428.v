(* BSIM7_5428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18294506934698 ops=30519289 p=12 *)
Lemma bsim_5428_00 : halts (TM_from_str "1RB1RA_1RC1RF_1LD1LE_1LF1LC_1LC0LC_0RG0LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30519305). vm_cast_no_check (eq_refl (Some true)). Qed.
