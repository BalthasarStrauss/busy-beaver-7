(* BSIM7_268.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 268) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=380862720550 ops=64082746 p=12 *)
Lemma bsim_268_00 : halts (TM_from_str "1RB0LB_1LC1LD_1LD1LA_1RG0RE_1LF1RE_1RF0LC_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64082762). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=461498559007 ops=65561674 p=12 *)
Lemma bsim_268_01 : halts (TM_from_str "1RB0LE_1RC0RE_1LD0LA_---1LC_1RF1LA_1RG0RB_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65561690). vm_cast_no_check (eq_refl (Some true)). Qed.
