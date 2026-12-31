(* BSIM7_17891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24408043861496 ops=20184123 p=7 *)
Lemma bsim_17891_00 : halts (TM_from_str "1RB0LF_0RC0RD_0LD0RG_1RE0LC_1LA1RD_0RD1LF_0RA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20184139). vm_cast_no_check (eq_refl (Some true)). Qed.
