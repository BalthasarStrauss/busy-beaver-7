(* BSIM7_3346.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=259133748321 ops=38323197 p=8 *)
Lemma bsim_3346_00 : halts (TM_from_str "1RB1RB_0LC0LD_0LD1LC_0LE0RA_1RE1RF_1LC1RG_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38323213). vm_cast_no_check (eq_refl (Some true)). Qed.
