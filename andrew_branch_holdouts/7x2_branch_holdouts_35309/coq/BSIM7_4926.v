(* BSIM7_4926.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329698555510253 ops=68814841 p=12 *)
Lemma bsim_4926_00 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_0RF0RG_0LC1RB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68814857). vm_cast_no_check (eq_refl (Some true)). Qed.
