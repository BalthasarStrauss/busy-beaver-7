(* BSIM7_1498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9891222640935 ops=24260784 p=9 *)
Lemma bsim_1498_00 : halts (TM_from_str "1RB0LE_1LC0LG_1LD1LB_0RA0LD_0RF---_0RD1RF_1LA1RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24260800). vm_cast_no_check (eq_refl (Some true)). Qed.
