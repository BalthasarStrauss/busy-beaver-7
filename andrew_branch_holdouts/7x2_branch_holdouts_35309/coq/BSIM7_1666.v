(* BSIM7_1666.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1498048991821 ops=4025344 p=12 *)
Lemma bsim_1666_00 : halts (TM_from_str "1RB0LA_0RC0RB_0LD1RF_1LE0RG_---1RF_1RD1LA_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4025360). vm_cast_no_check (eq_refl (Some true)). Qed.
