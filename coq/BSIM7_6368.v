(* BSIM7_6368.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36245376252114 ops=38094689 p=12 *)
Lemma bsim_6368_00 : halts (TM_from_str "1RB0RE_1LC0RC_1RD1LC_0RG1RA_1RF1LF_0LC0RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38094705). vm_cast_no_check (eq_refl (Some true)). Qed.
