(* BSIM7_6288.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20458444806576 ops=24876786 p=10 *)
Lemma bsim_6288_00 : halts (TM_from_str "1RB0RG_1RC0RC_0RD1RA_1LE1RA_0LE1LF_1RC0LF_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24876802). vm_cast_no_check (eq_refl (Some true)). Qed.
