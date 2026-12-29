(* BSIM7_6682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=9523248471 ops=180003819 p=12 *)
Lemma bsim_6682_00 : ~ halts (TM_from_str "1RB0RG_0LC0RB_0RA1LD_0LE1LF_1LB0LA_1LA1RD_---0LD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 180003835). vm_cast_no_check (eq_refl (Some false)). Qed.
