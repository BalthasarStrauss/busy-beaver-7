(* BSIM7_4748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=2314692934 ops=57533729 p=6 *)
Lemma bsim_4748_00 : ~ halts (TM_from_str "1RB1LG_1LC---_0LD1LC_1RE1RF_1RF1RE_1RG0RD_0RA0LC") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 57533745). vm_cast_no_check (eq_refl (Some false)). Qed.
