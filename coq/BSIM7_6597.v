(* BSIM7_6597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153120171750138 ops=34785456 p=8 *)
Lemma bsim_6597_00 : halts (TM_from_str "1RB1LF_1RC0RF_1RD0RE_1LE1LB_1LD1RA_1RG0LA_---0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34785472). vm_cast_no_check (eq_refl (Some true)). Qed.
