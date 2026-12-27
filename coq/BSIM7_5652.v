(* BSIM7_5652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138859050811575 ops=35673325 p=12 *)
Lemma bsim_5652_00 : halts (TM_from_str "1RB0RD_1RC0RG_1LD0LE_1RA0LC_1LF1LC_0RD0LG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35673341). vm_cast_no_check (eq_refl (Some true)). Qed.
