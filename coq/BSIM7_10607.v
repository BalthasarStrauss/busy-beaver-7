(* BSIM7_10607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52305412597002 ops=29093003 p=10 *)
Lemma bsim_10607_00 : halts (TM_from_str "1RB0LG_1LC1RD_---1LA_1RF0RE_1RD0LB_1RB0RC_0RF0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29093019). vm_cast_no_check (eq_refl (Some true)). Qed.
