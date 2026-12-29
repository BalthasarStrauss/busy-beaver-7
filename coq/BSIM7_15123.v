(* BSIM7_15123.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18688436891718 ops=22135641 p=9 *)
Lemma bsim_15123_00 : halts (TM_from_str "1RB0RF_1RC0LC_1LD1RG_1LB0RE_0LF1LF_0LD---_0RA0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.
