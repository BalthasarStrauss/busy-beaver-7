(* BSIM7_11574.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91623449059007 ops=31518093 p=7 *)
Lemma bsim_11574_00 : halts (TM_from_str "1RB1RE_0LC0LE_1LD0RC_1RA0LF_0RB1LC_0LE1LG_0RE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.
