(* BSIM7_6437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59171206820851 ops=125738660 p=6 *)
Lemma bsim_6437_00 : halts (TM_from_str "1RB---_0LC0RC_1LG0LD_1LE1LA_1LF0RG_1LB0LE_1RE0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 125738676). vm_cast_no_check (eq_refl (Some true)). Qed.
