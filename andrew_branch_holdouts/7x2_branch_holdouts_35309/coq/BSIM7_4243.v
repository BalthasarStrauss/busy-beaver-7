(* BSIM7_4243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724199961 ops=48019554 p=12 *)
Lemma bsim_4243_00 : halts (TM_from_str "1RB1RE_1LC1RF_---1LD_1RA1LC_1RA1LF_0RG0LE_1LC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
