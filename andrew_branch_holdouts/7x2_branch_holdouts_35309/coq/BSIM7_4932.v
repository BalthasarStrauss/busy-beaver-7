(* BSIM7_4932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329698607399871 ops=68814841 p=12 *)
Lemma bsim_4932_00 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF1RG_0LB0LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68814857). vm_cast_no_check (eq_refl (Some true)). Qed.
