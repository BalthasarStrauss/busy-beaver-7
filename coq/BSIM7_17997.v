(* BSIM7_17997.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737425445471 ops=20322167 p=10 *)
Lemma bsim_17997_00 : halts (TM_from_str "1RB0RD_1LC---_1RF0LD_1LE1RB_1LC1RC_1RG0RG_0RA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20322183). vm_cast_no_check (eq_refl (Some true)). Qed.
