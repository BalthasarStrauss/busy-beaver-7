(* BSIM7_11628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91782935924179 ops=41606316 p=12 *)
Lemma bsim_11628_00 : halts (TM_from_str "1RB---_1LC1RB_1LD0LB_1RE0LC_0RF1RE_1RG0RF_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41606332). vm_cast_no_check (eq_refl (Some true)). Qed.
