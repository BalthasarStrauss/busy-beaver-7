(* BSIM7_3105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78227880694384 ops=37224922 p=8 *)
Lemma bsim_3105_00 : halts (TM_from_str "1RB0LE_0RC0RB_1RD1LC_1LA1RF_0LD0LE_1RA1RG_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37224938). vm_cast_no_check (eq_refl (Some true)). Qed.
