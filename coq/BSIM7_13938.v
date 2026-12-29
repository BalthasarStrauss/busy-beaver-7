(* BSIM7_13938.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77387416723 ops=23080421 p=12 *)
Lemma bsim_13938_00 : halts (TM_from_str "1RB1LG_1RC1LB_1LD1RF_1RA1LE_---0LD_0RG0RA_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23080437). vm_cast_no_check (eq_refl (Some true)). Qed.
