(* BSIM7_11606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26469765922 ops=37773080 p=6 *)
Lemma bsim_11606_00 : halts (TM_from_str "1RB0RC_0LC0RF_0RD1LB_1LE0RG_0LF0LB_1RA0LD_1LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37773096). vm_cast_no_check (eq_refl (Some true)). Qed.
