(* BSIM7_15344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41786296726974 ops=25942336 p=10 *)
Lemma bsim_15344_00 : halts (TM_from_str "1RB0LE_1LC1RE_0RA0LD_0LB0LD_1RF1RB_0RC1RG_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25942352). vm_cast_no_check (eq_refl (Some true)). Qed.
