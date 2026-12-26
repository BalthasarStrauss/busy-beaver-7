(* BSIM7_1618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88715833516 ops=24968023 p=6 *)
Lemma bsim_1618_00 : halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB0RG_1RA1LC_0LB0LG_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24968039). vm_cast_no_check (eq_refl (Some true)). Qed.
