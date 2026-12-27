(* BSIM7_10103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735494854758 ops=27083432 p=12 *)
Lemma bsim_10103_00 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RG_1LF1LB_0RF1RA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
