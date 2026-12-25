(* BSIM7_1327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34659665181709 ops=20414116 p=12 *)
Lemma bsim_1327_00 : halts (TM_from_str "1RB1RG_1LC0LB_1RD0LB_1RE0RC_0RA1RF_1RG---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20414132). vm_cast_no_check (eq_refl (Some true)). Qed.
