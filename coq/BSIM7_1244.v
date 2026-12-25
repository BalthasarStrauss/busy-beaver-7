(* BSIM7_1244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33909019894879 ops=22385413 p=12 *)
Lemma bsim_1244_00 : halts (TM_from_str "1RB1RE_0RC0RG_1LD0LE_1RC0RA_1LF1RD_0LA0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22385429). vm_cast_no_check (eq_refl (Some true)). Qed.
