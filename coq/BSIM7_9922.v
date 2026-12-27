(* BSIM7_9922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44207951757530 ops=43350230 p=8 *)
Lemma bsim_9922_00 : halts (TM_from_str "1RB0RC_0LC0RG_1LF1LD_0LE0RE_0LC1LE_1RF0RA_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43350246). vm_cast_no_check (eq_refl (Some true)). Qed.
