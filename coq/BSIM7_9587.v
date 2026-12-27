(* BSIM7_9587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17304104825026 ops=22135641 p=9 *)
Lemma bsim_9587_00 : halts (TM_from_str "1RB0RF_1RC0LC_1LD1RG_0LF0LE_1LB0RD_0LE---_0RA0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.
