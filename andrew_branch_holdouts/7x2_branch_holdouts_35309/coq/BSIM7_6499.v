(* BSIM7_6499.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6499) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=7317282063 ops=145249576 p=12 *)
Lemma bsim_6499_00 : ~ halts (TM_from_str "1RB0LC_0RC0RB_1RD0LA_1LE1RG_---1LF_0LA1LG_0LD0RB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 145249592). vm_cast_no_check (eq_refl (Some false)). Qed.
