(* BSIM7_18677.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18677) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32037301543179 ops=22817443 p=12 *)
Lemma bsim_18677_00 : halts (TM_from_str "1RB---_0LC0RG_0LF0RD_1RE0LF_1LD1RA_1LD0RB_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22817459). vm_cast_no_check (eq_refl (Some true)). Qed.
