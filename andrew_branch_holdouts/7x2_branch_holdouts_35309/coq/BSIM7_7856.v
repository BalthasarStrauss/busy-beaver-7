(* BSIM7_7856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3444248838232802 ops=540982293 p=12 *)
Lemma bsim_7856_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1RG_0LC1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 540982309). vm_cast_no_check (eq_refl (Some true)). Qed.
