(* BSIM7_2458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109409244246810 ops=33896580 p=12 *)
Lemma bsim_2458_00 : halts (TM_from_str "1RB0RC_1LC0RE_1LD0LB_1LA0LE_0LF0RE_0RA1LG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33896596). vm_cast_no_check (eq_refl (Some true)). Qed.
