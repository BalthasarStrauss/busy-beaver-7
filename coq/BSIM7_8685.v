(* BSIM7_8685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211748569341 ops=40360561 p=12 *)
Lemma bsim_8685_00 : halts (TM_from_str "1RB0LC_0RC0LA_1LD1RG_1LE0LB_---0LF_1LB1RA_0RC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40360577). vm_cast_no_check (eq_refl (Some true)). Qed.
