(* BSIM7_4974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100830013238082 ops=20594310 p=12 *)
Lemma bsim_4974_00 : halts (TM_from_str "1RB1RA_0RC1RD_0LD0RF_1LE0RG_1RF0LE_1RA1RB_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20594326). vm_cast_no_check (eq_refl (Some true)). Qed.
