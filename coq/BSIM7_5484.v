(* BSIM7_5484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082631700351 ops=34823608 p=12 *)
Lemma bsim_5484_00 : halts (TM_from_str "1RB1LF_0RC1RG_0RD1RC_1LD1RE_1RC0RA_1LB0LF_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34823624). vm_cast_no_check (eq_refl (Some true)). Qed.
