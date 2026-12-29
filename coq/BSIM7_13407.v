(* BSIM7_13407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147332698275940 ops=32903233 p=12 *)
Lemma bsim_13407_00 : halts (TM_from_str "1RB0RA_1LC1LB_1RA0LD_1LE1LC_1LB0RF_1LC0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32903249). vm_cast_no_check (eq_refl (Some true)). Qed.
