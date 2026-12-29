(* BSIM7_7459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83195077537 ops=342515036 p=6 *)
Lemma bsim_7459_00 : halts (TM_from_str "1RB0RD_1RC0LE_0RD0RG_1RE0RG_1LB1RF_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 342515052). vm_cast_no_check (eq_refl (Some true)). Qed.
