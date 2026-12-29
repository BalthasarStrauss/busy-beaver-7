(* BSIM7_2496.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11929934740437 ops=17141432 p=12 *)
Lemma bsim_2496_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RB1LD_0LE0LF_1LC0RF_1LD0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141448). vm_cast_no_check (eq_refl (Some true)). Qed.
