(* BSIM7_15372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84757830819699 ops=26468735 p=7 *)
Lemma bsim_15372_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LD1RG_0LF1LE_1RC0LC_1LA1LF_1RA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26468751). vm_cast_no_check (eq_refl (Some true)). Qed.
