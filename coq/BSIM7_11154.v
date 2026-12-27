(* BSIM7_11154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77185089443767 ops=43226686 p=10 *)
Lemma bsim_11154_00 : halts (TM_from_str "1RB0RA_1LC0RG_1LD1LC_1LE1LE_0LF0LB_1RA1RB_---1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43226702). vm_cast_no_check (eq_refl (Some true)). Qed.
