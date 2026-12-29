(* BSIM7_14835.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14835) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=9441755926 ops=4375695 p=12 *)
Lemma bsim_14835_00 : ~ halts (TM_from_str "1RB1LA_1LA1RC_1RA0RD_0RE0LF_1LA1LD_0LE0LG_---1LB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 4375711). vm_cast_no_check (eq_refl (Some false)). Qed.
