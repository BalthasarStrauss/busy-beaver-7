(* BSIM7_1150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3692467929335 ops=22407496 p=12 *)
Lemma bsim_1150_00 : halts (TM_from_str "1RB0LB_1LA1LC_1LD0LD_1RC0LE_1RF1RC_0RG---_1RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22407512). vm_cast_no_check (eq_refl (Some true)). Qed.
