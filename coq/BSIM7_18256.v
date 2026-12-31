(* BSIM7_18256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546887364179 ops=22329998 p=12 *)
Lemma bsim_18256_00 : halts (TM_from_str "1RB0LB_1LC1LG_1LE0RD_1RC1RD_0LA1LF_1LE0LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22330014). vm_cast_no_check (eq_refl (Some true)). Qed.
