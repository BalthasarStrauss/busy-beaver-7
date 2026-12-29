(* BSIM7_11943.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109714937331410 ops=21626814 p=12 *)
Lemma bsim_11943_00 : halts (TM_from_str "1RB1RD_1RC0RG_1LA1RG_0RE1LE_0RF0LE_1LC---_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21626830). vm_cast_no_check (eq_refl (Some true)). Qed.
