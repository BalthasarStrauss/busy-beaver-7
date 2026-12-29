(* BSIM7_14698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65507023707109 ops=24419043 p=7 *)
Lemma bsim_14698_00 : halts (TM_from_str "1RB0RE_0RC---_1RD0LG_0RE0RF_1LC0LE_1LE1RA_0LF0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24419059). vm_cast_no_check (eq_refl (Some true)). Qed.
