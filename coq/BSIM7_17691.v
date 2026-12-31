(* BSIM7_17691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301629739428 ops=24883587 p=12 *)
Lemma bsim_17691_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC0RE_0LG---_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24883603). vm_cast_no_check (eq_refl (Some true)). Qed.
