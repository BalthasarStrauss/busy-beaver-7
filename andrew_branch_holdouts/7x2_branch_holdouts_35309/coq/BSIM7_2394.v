(* BSIM7_2394.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2394) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16399532473 ops=15520644 p=12 *)
Lemma bsim_2394_00 : halts (TM_from_str "1RB1LD_1LC1RE_1RF0LD_1LA0RF_1RA1RE_1LG1RD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 15520660). vm_cast_no_check (eq_refl (Some true)). Qed.
