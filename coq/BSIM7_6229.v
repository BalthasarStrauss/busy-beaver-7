(* BSIM7_6229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=383119925332537 ops=37841621 p=12 *)
Lemma bsim_6229_00 : halts (TM_from_str "1RB0RB_1LB1RC_0RE1LD_1RC0LD_1RA1RF_0RG0LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37841637). vm_cast_no_check (eq_refl (Some true)). Qed.
