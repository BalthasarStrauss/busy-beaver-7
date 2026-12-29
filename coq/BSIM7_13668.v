(* BSIM7_13668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42705554605830 ops=20234626 p=12 *)
Lemma bsim_13668_00 : halts (TM_from_str "1RB1RD_1LC1RD_1LD0LC_1RE0LC_0RG1RF_0RA---_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20234642). vm_cast_no_check (eq_refl (Some true)). Qed.
