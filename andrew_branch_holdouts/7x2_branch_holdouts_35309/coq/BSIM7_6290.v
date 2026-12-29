(* BSIM7_6290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12890825005 ops=110473115 p=11 *)
Lemma bsim_6290_00 : halts (TM_from_str "1RB0RD_1RC1RF_0LD0RG_1RG1LE_1LA0LE_1RA0RB_1LA---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 110473131). vm_cast_no_check (eq_refl (Some true)). Qed.
