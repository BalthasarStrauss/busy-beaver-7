(* BSIM7_5071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=555571054118 ops=20418964 p=10 *)
Lemma bsim_5071_00 : halts (TM_from_str "1RB0RD_1LC1LE_1LD0LB_1RA0LC_0LF0RA_0RD1LG_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20418980). vm_cast_no_check (eq_refl (Some true)). Qed.
