(* BSIM7_8496.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22537088901 ops=40148510 p=12 *)
Lemma bsim_8496_00 : halts (TM_from_str "1RB0LG_1LC1RE_1RD0LB_1LF0RE_0RD0LA_0LE---_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40148526). vm_cast_no_check (eq_refl (Some true)). Qed.
