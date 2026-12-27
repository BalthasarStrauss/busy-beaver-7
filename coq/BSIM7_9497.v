(* BSIM7_9497.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117819239227 ops=42589207 p=9 *)
Lemma bsim_9497_00 : halts (TM_from_str "1RB1RD_1LC0LF_1LE0RA_1RC0RC_0LA1LB_0LB0LG_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 42589223). vm_cast_no_check (eq_refl (Some true)). Qed.
