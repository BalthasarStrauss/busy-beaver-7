(* BSIM7_18003.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18003) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186785368 ops=21075990 p=12 *)
Lemma bsim_18003_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RB1RE_0RF0LG_---0LG_1RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
