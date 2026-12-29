(* BSIM7_6420.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148105493137 ops=122046826 p=8 *)
Lemma bsim_6420_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LD0RD_0RE0LA_0LF1RG_1RA0LB_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 122046842). vm_cast_no_check (eq_refl (Some true)). Qed.
