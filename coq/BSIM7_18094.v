(* BSIM7_18094.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18094) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26649390578366 ops=21039940 p=12 *)
Lemma bsim_18094_00 : halts (TM_from_str "1RB1LD_1RC0LE_1LC0RA_0LA0LD_0LC1RF_1RG---_0RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21039956). vm_cast_no_check (eq_refl (Some true)). Qed.
