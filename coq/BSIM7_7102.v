(* BSIM7_7102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91312022851 ops=22301557 p=12 *)
Lemma bsim_7102_00 : halts (TM_from_str "1RB1RC_0LA1RB_1LD1RG_---1LE_1LF1LG_1RA0LD_0LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22301573). vm_cast_no_check (eq_refl (Some true)). Qed.
