(* BSIM7_16897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69339608735 ops=23360317 p=12 *)
Lemma bsim_16897_00 : halts (TM_from_str "1RB1LC_1LC0RA_0LD1LB_1RE1LG_1RF1RG_---1RE_1RC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23360333). vm_cast_no_check (eq_refl (Some true)). Qed.
