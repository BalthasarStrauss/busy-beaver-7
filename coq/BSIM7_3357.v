(* BSIM7_3357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57329830102 ops=38470094 p=5 *)
Lemma bsim_3357_00 : halts (TM_from_str "1RB0RG_1RC0RE_1LD1RA_0LF0LC_0RB0RD_0LA0LF_1LA---") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 38470110). vm_cast_no_check (eq_refl (Some true)). Qed.
