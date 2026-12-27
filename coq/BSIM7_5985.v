(* BSIM7_5985.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89392103762215 ops=30718266 p=12 *)
Lemma bsim_5985_00 : halts (TM_from_str "1RB0RA_1LC0RG_1RG1LD_1RE0LF_1LC1RF_1LF0LE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718282). vm_cast_no_check (eq_refl (Some true)). Qed.
