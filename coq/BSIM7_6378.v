(* BSIM7_6378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49727756125561 ops=20769865 p=10 *)
Lemma bsim_6378_00 : halts (TM_from_str "1RB0RF_1LC1RD_1LA0LC_1RE---_1LE1RF_1RG0LA_1RB0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20769881). vm_cast_no_check (eq_refl (Some true)). Qed.
