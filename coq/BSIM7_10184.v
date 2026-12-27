(* BSIM7_10184.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10184) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90373950962 ops=39448058 p=12 *)
Lemma bsim_10184_00 : halts (TM_from_str "1RB0LE_1LC1RG_1LA1RD_---0RE_1RC0LF_0RB0LG_0RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39448074). vm_cast_no_check (eq_refl (Some true)). Qed.
