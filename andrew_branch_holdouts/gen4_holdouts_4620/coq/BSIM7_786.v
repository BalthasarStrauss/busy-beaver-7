(* BSIM7_786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124912876749 ops=1901095905 p=12 *)
Lemma bsim_786_00 : halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA1LD_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1901095921). vm_cast_no_check (eq_refl (Some true)). Qed.
