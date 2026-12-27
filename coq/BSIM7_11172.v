(* BSIM7_11172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429529653433 ops=46401230 p=12 *)
Lemma bsim_11172_00 : halts (TM_from_str "1RB1RF_0LC0RG_0RA0RD_1LE0LD_1LC0LE_1RA0LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46401246). vm_cast_no_check (eq_refl (Some true)). Qed.
