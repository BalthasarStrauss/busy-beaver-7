(* BSIM7_4773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22202863913979 ops=23088571 p=4 *)
Lemma bsim_4773_00 : halts (TM_from_str "1RB0RB_0LC---_1LE1LD_1LB0LD_1RF0LC_1RA0RG_0RE1LC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23088587). vm_cast_no_check (eq_refl (Some true)). Qed.
