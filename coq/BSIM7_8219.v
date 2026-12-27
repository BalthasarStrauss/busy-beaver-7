(* BSIM7_8219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52284205468832 ops=38415145 p=12 *)
Lemma bsim_8219_00 : halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_1RF0LF_0RB0RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38415161). vm_cast_no_check (eq_refl (Some true)). Qed.
