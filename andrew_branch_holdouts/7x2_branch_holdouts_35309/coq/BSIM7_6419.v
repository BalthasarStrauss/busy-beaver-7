(* BSIM7_6419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148013906025 ops=121996582 p=8 *)
Lemma bsim_6419_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LD0RD_0RE0LA_0LF1RG_1RA1RD_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 121996598). vm_cast_no_check (eq_refl (Some true)). Qed.
