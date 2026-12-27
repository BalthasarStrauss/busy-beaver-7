(* BSIM7_11152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75190945147469 ops=42744234 p=12 *)
Lemma bsim_11152_00 : halts (TM_from_str "1RB0RG_1LC0RD_0LC1LA_1RG1RE_1RF---_1RA0RD_1RB0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42744250). vm_cast_no_check (eq_refl (Some true)). Qed.
