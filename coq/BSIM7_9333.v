(* BSIM7_9333.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9333) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187037406785811 ops=41854392 p=12 *)
Lemma bsim_9333_00 : halts (TM_from_str "1RB0LA_1RC1LC_1LD0RD_---0RE_0RF1RE_1LF1RG_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41854408). vm_cast_no_check (eq_refl (Some true)). Qed.
