(* BSIM7_8358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34374054925983 ops=39246171 p=12 *)
Lemma bsim_8358_00 : halts (TM_from_str "1RB0RA_1RC1LC_0LD1RA_0LE1LD_1LB0RF_1RG---_0LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39246187). vm_cast_no_check (eq_refl (Some true)). Qed.
