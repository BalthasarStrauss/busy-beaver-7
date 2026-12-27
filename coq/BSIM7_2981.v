(* BSIM7_2981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19698018458793 ops=26905810 p=12 *)
Lemma bsim_2981_00 : halts (TM_from_str "1RB1LB_1RC0LB_1RD1RF_1LE0RC_---1LB_1RG0RB_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26905826). vm_cast_no_check (eq_refl (Some true)). Qed.
