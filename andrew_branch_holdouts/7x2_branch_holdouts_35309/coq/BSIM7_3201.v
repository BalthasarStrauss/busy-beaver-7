(* BSIM7_3201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36598265168 ops=26770646 p=12 *)
Lemma bsim_3201_00 : halts (TM_from_str "1RB1LE_1RC0RA_1LD1RF_---1LE_0LA0LB_0RG0RE_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26770662). vm_cast_no_check (eq_refl (Some true)). Qed.
