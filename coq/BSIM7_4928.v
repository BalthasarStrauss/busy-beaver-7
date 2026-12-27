(* BSIM7_4928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=143752689148068 ops=28236767 p=12 *)
Lemma bsim_4928_00 : halts (TM_from_str "1RB0LD_0RC1RE_0RD1RE_1LA1RG_0RF0RA_1LD0LA_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28236783). vm_cast_no_check (eq_refl (Some true)). Qed.
