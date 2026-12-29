(* BSIM7_608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35113209594 ops=25633863 p=12 *)
Lemma bsim_608_00 : halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633879). vm_cast_no_check (eq_refl (Some true)). Qed.
