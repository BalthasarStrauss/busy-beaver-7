(* BSIM7_16257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43167181792 ops=21075990 p=12 *)
Lemma bsim_16257_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RB0RE_1RF1RG_---0LA_0LG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
