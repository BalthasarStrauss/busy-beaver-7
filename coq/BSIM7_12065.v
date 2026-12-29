(* BSIM7_12065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12065) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66719880146570 ops=36660487 p=12 *)
Lemma bsim_12065_00 : halts (TM_from_str "1RB1RA_1RC0RA_0LD0LG_1RA1LE_1LC1LF_1LE0LB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36660503). vm_cast_no_check (eq_refl (Some true)). Qed.
