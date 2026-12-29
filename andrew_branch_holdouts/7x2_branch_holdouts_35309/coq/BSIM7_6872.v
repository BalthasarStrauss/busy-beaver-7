(* BSIM7_6872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19766213114 ops=224574851 p=12 *)
Lemma bsim_6872_00 : halts (TM_from_str "1RB0LE_0RC1RG_1RD0LA_1RE1RA_1LC1RF_1RE0RD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 224574867). vm_cast_no_check (eq_refl (Some true)). Qed.
