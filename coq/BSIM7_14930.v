(* BSIM7_14930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34313796560503 ops=20792497 p=9 *)
Lemma bsim_14930_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0LF_0LC1LD_0RB0RA_1LG1RA_1RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20792513). vm_cast_no_check (eq_refl (Some true)). Qed.
