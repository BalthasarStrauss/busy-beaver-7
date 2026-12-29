(* BSIM7_6441.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6441) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=470476920171 ops=125875050 p=6 *)
Lemma bsim_6441_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB1RG_1RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 125875066). vm_cast_no_check (eq_refl (Some true)). Qed.
