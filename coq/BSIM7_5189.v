(* BSIM7_5189.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24087676897954 ops=20127454 p=8 *)
Lemma bsim_5189_00 : halts (TM_from_str "1RB0LB_1LC1RF_---0LD_0LE1LD_1LA1LD_1RG0RF_1LD0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20127470). vm_cast_no_check (eq_refl (Some true)). Qed.
