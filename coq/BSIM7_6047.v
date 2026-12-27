(* BSIM7_6047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=242442655245479 ops=37273783 p=12 *)
Lemma bsim_6047_00 : halts (TM_from_str "1RB1LF_1RC1LA_0RD1RG_1RE0LA_0LB0RD_1LD0LD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37273799). vm_cast_no_check (eq_refl (Some true)). Qed.
