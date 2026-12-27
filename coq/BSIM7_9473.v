(* BSIM7_9473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29695893014 ops=42561363 p=12 *)
Lemma bsim_9473_00 : halts (TM_from_str "1RB0RD_1LC0LF_1RD0LB_1RA1RE_0RD0RA_0LA0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42561379). vm_cast_no_check (eq_refl (Some true)). Qed.
