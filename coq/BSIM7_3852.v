(* BSIM7_3852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65128425218 ops=30074116 p=12 *)
Lemma bsim_3852_00 : halts (TM_from_str "1RB1LF_1RC1RA_0LD1RE_0LA1LD_0RG1RB_1RA0RD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30074132). vm_cast_no_check (eq_refl (Some true)). Qed.
