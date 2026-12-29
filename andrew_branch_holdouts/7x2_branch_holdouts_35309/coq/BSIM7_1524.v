(* BSIM7_1524.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1524) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=971496361 ops=2767115 p=8 *)
Lemma bsim_1524_00 : ~ halts (TM_from_str "1RB0RA_0LC0RA_1LE0LD_1RC1RA_1LA0LF_1LB0LG_1LF---") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 2767131). vm_cast_no_check (eq_refl (Some false)). Qed.
