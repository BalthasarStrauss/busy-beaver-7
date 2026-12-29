(* BSIM7_4947.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329698555510257 ops=68814843 p=12 *)
Lemma bsim_4947_00 : halts (TM_from_str "1RB1RE_1RC1LD_1LD0RA_---0LE_1RF0LE_0RG0RD_0LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68814859). vm_cast_no_check (eq_refl (Some true)). Qed.
