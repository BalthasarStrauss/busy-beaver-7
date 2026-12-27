(* BSIM7_2121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=317122968847693 ops=30045916 p=12 *)
Lemma bsim_2121_00 : halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1LE0LB_1RE0RB_1RA1RD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30045932). vm_cast_no_check (eq_refl (Some true)). Qed.
