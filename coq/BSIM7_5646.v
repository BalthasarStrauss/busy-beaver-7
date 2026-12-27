(* BSIM7_5646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1677341106755 ops=35491052 p=12 *)
Lemma bsim_5646_00 : halts (TM_from_str "1RB1LE_1RC0RA_1RD0LD_1LA0RD_0LF0LC_1LG1RA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35491068). vm_cast_no_check (eq_refl (Some true)). Qed.
