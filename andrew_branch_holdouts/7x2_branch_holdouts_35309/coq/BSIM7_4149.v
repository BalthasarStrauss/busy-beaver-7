(* BSIM7_4149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112318299834337 ops=45589185 p=12 *)
Lemma bsim_4149_00 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1RC_1RF0LA_0LB1LF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45589201). vm_cast_no_check (eq_refl (Some true)). Qed.
