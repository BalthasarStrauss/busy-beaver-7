(* BSIM7_13688.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74224000614996 ops=20827929 p=12 *)
Lemma bsim_13688_00 : halts (TM_from_str "1RB1RG_0RC0RB_0RD1RA_1LE0LF_0LD1RC_0LA0LD_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20827945). vm_cast_no_check (eq_refl (Some true)). Qed.
