(* BSIM7_12602.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12602) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=244546635332 ops=41087363 p=12 *)
Lemma bsim_12602_00 : halts (TM_from_str "1RB0RC_1LC1LF_1LE1LD_0LC0LA_0RE1RA_1RG0RB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41087379). vm_cast_no_check (eq_refl (Some true)). Qed.
