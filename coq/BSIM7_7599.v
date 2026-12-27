(* BSIM7_7599.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7599) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113851160442452 ops=25461374 p=12 *)
Lemma bsim_7599_00 : halts (TM_from_str "1RB0LA_1RC1LD_1LB0RF_0LE0LB_0RF0RE_1RG1LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25461390). vm_cast_no_check (eq_refl (Some true)). Qed.
