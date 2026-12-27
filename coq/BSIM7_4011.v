(* BSIM7_4011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47916708958361 ops=20122919 p=12 *)
Lemma bsim_4011_00 : halts (TM_from_str "1RB1RB_0RC1RF_1LD0RF_0RE0LD_1LC1RE_1LG1RC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20122935). vm_cast_no_check (eq_refl (Some true)). Qed.
