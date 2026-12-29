(* BSIM7_12776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10483169727354 ops=21471850 p=12 *)
Lemma bsim_12776_00 : halts (TM_from_str "1RB1LA_0RC1RF_1RD1RG_1RE0LB_1LF0LE_0RA0LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21471866). vm_cast_no_check (eq_refl (Some true)). Qed.
