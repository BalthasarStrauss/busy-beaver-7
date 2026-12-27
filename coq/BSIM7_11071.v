(* BSIM7_11071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61360770028438 ops=28154106 p=12 *)
Lemma bsim_11071_00 : halts (TM_from_str "1RB0RG_1LC0RE_1RD1RC_1RE0LD_1LF1RG_---1LD_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28154122). vm_cast_no_check (eq_refl (Some true)). Qed.
