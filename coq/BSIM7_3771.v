(* BSIM7_3771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17409729497446 ops=20193260 p=12 *)
Lemma bsim_3771_00 : halts (TM_from_str "1RB1LE_1RC1LB_1RD1RF_1RE0LB_1LA0LE_0RG0RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20193276). vm_cast_no_check (eq_refl (Some true)). Qed.
