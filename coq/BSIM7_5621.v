(* BSIM7_5621.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1187506330682 ops=32149080 p=8 *)
Lemma bsim_5621_00 : halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1RE1LE_0RC0RF_1RA1LE_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32149096). vm_cast_no_check (eq_refl (Some true)). Qed.
