(* BSIM7_18244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39209587386 ops=22293003 p=12 *)
Lemma bsim_18244_00 : halts (TM_from_str "1RB1LE_1RC1RA_1LD1RE_1RA1LD_0RG0LF_1RB1LB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22293019). vm_cast_no_check (eq_refl (Some true)). Qed.
