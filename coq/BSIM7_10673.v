(* BSIM7_10673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175921969510841 ops=38797678 p=12 *)
Lemma bsim_10673_00 : halts (TM_from_str "1RB0LG_1LC0LC_1RD1LB_0RF1RE_1RA1RE_---1RG_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38797694). vm_cast_no_check (eq_refl (Some true)). Qed.
