(* BSIM7_15351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15639488465685 ops=26403157 p=12 *)
Lemma bsim_15351_00 : halts (TM_from_str "1RB0LG_1LC1RF_---0LD_1LE1LD_1RB1RA_0RE1RG_0RB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26403173). vm_cast_no_check (eq_refl (Some true)). Qed.
