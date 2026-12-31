(* BSIM7_16364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1091241949348 ops=20589776 p=10 *)
Lemma bsim_16364_00 : halts (TM_from_str "1RB1RB_1RC0RA_1LD0RB_0LE0LC_0LF1LC_1LG0LG_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20589792). vm_cast_no_check (eq_refl (Some true)). Qed.
