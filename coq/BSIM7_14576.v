(* BSIM7_14576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25010261589625 ops=20926115 p=12 *)
Lemma bsim_14576_00 : halts (TM_from_str "1RB0RC_1LA1RF_1RF1RD_1LE1RA_0LC0LE_1LC0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20926131). vm_cast_no_check (eq_refl (Some true)). Qed.
