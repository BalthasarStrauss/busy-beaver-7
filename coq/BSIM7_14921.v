(* BSIM7_14921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12409273722599 ops=26155247 p=12 *)
Lemma bsim_14921_00 : halts (TM_from_str "1RB0RG_1LC1RD_0RD0LC_1LE1RD_1LC1LF_---1RA_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26155263). vm_cast_no_check (eq_refl (Some true)). Qed.
