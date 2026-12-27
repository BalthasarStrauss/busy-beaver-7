(* BSIM7_6771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1584614889478 ops=35728554 p=12 *)
Lemma bsim_6771_00 : halts (TM_from_str "1RB1RG_1RC1RA_0LD0LF_0RB1LE_1LF0LC_1RC1RD_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35728570). vm_cast_no_check (eq_refl (Some true)). Qed.
