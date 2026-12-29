(* BSIM7_14059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=22900486101 ops=22092242 p=10 *)
Lemma bsim_14059_00 : ~ halts (TM_from_str "1RB0LF_0LC0RG_1RC0RD_1RE1RA_1LA1RD_0LC1LA_1RE---") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 22092258). vm_cast_no_check (eq_refl (Some false)). Qed.
