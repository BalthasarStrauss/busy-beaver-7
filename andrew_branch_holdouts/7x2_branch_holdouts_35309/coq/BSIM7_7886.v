(* BSIM7_7886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=44249108416 ops=677803926 p=7 *)
Lemma bsim_7886_00 : ~ halts (TM_from_str "1RB0RD_1RC0RF_1RD1RG_1LE1RD_0RA0LF_1LA0LE_---1RA") c0.
Proof. apply (accel_nonhalts _ 7 (N.to_nat 200000) 677803942). vm_cast_no_check (eq_refl (Some false)). Qed.
