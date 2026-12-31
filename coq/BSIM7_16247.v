(* BSIM7_16247.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16247) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186785368 ops=21075990 p=12 *)
Lemma bsim_16247_00 : halts (TM_from_str "1RB0RB_0RC1RE_1LC0LD_1RB1LD_1RB1RF_1RG0LA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
