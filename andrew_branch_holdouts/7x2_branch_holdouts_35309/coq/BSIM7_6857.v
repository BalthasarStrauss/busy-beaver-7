(* BSIM7_6857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=143988477255 ops=222970162 p=4 *)
Lemma bsim_6857_00 : halts (TM_from_str "1RB0RA_0RC---_1LD0LA_0RE0RA_1LF1RD_0LG0LF_0LA0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 222970178). vm_cast_no_check (eq_refl (Some true)). Qed.
