(* BSIM7_12719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284262368621911 ops=33328632 p=12 *)
Lemma bsim_12719_00 : halts (TM_from_str "1RB0LE_1RC1RE_0LD0RC_1LB0LA_1LF1RE_0LG1LD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33328648). vm_cast_no_check (eq_refl (Some true)). Qed.
