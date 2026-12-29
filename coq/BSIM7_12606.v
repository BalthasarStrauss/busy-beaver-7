(* BSIM7_12606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42753220060136 ops=41202548 p=12 *)
Lemma bsim_12606_00 : halts (TM_from_str "1RB0RD_1RC0RA_1LD1LC_1RE0LC_1RG1RF_1LF1RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41202564). vm_cast_no_check (eq_refl (Some true)). Qed.
