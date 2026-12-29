(* BSIM7_7021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11377183412 ops=239389156 p=9 *)
Lemma bsim_7021_00 : halts (TM_from_str "1RB0LB_0LC0RC_1RA1LD_1LE0LA_1RF1LG_---1RB_1LF1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 239389172). vm_cast_no_check (eq_refl (Some true)). Qed.
