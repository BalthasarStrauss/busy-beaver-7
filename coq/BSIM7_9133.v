(* BSIM7_9133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25000350767621 ops=28866288 p=12 *)
Lemma bsim_9133_00 : halts (TM_from_str "1RB0LC_1LC0LD_1LA1LC_---1RE_1RF0RA_0LE1RG_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28866304). vm_cast_no_check (eq_refl (Some true)). Qed.
