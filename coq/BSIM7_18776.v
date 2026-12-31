(* BSIM7_18776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15058313993327 ops=24846812 p=9 *)
Lemma bsim_18776_00 : halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_0LC0LB_1RF---_1RG1RB_1RC0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24846828). vm_cast_no_check (eq_refl (Some true)). Qed.
