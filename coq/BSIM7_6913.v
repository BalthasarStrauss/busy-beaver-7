(* BSIM7_6913.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41743309216726 ops=35348166 p=12 *)
Lemma bsim_6913_00 : halts (TM_from_str "1RB0LE_0RC1RA_1RD1LA_1LE0RB_0LF1LD_0LG0LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35348182). vm_cast_no_check (eq_refl (Some true)). Qed.
