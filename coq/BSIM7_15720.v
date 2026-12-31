(* BSIM7_15720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=251773695173937 ops=27213039 p=12 *)
Lemma bsim_15720_00 : halts (TM_from_str "1RB0RG_0RC1RD_1RD0LF_1LE0RA_1RF0LE_1LC1RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27213055). vm_cast_no_check (eq_refl (Some true)). Qed.
