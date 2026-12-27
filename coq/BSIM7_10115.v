(* BSIM7_10115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171341270464419 ops=29362420 p=12 *)
Lemma bsim_10115_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LD0RD_1LA0RE_0LG1LF_0LE---_1RD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29362436). vm_cast_no_check (eq_refl (Some true)). Qed.
