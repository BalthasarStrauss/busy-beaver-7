(* BSIM7_6286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12890824555 ops=110473110 p=11 *)
Lemma bsim_6286_00 : halts (TM_from_str "1RB0RD_1RC1RF_0LD0LG_1RG1LE_1LA0LE_1RA0RB_1LA---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 110473126). vm_cast_no_check (eq_refl (Some true)). Qed.
