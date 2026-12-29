(* BSIM7_13739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57526906834 ops=21377175 p=12 *)
Lemma bsim_13739_00 : halts (TM_from_str "1RB1RD_0RC---_0RD1RC_1LE1RA_1LF0LA_1LD0LG_1RG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21377191). vm_cast_no_check (eq_refl (Some true)). Qed.
