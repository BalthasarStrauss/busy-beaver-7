(* BSIM7_10005.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10005) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429281760416 ops=43740786 p=12 *)
Lemma bsim_10005_00 : halts (TM_from_str "1RB0RF_1LC1RG_1RF0RD_0RF1LE_0LD0LE_1LC1RA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
