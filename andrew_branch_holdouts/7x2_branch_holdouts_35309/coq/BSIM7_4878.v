(* BSIM7_4878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158190262573 ops=65000952 p=12 *)
Lemma bsim_4878_00 : halts (TM_from_str "1RB0LB_0LC1RB_1LF1RD_1LE0RC_1LA1LD_1LG---_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.
