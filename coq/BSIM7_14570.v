(* BSIM7_14570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165098827292628 ops=20147017 p=12 *)
Lemma bsim_14570_00 : halts (TM_from_str "1RB0RF_1LC1RD_1LF0LD_1RE1LA_1RA1RD_1RG0LB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20147033). vm_cast_no_check (eq_refl (Some true)). Qed.
