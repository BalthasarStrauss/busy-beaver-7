(* BSIM7_11334.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11334) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=248021450228460 ops=46899979 p=12 *)
Lemma bsim_11334_00 : halts (TM_from_str "1RB1RF_0RC1RG_1RD1LC_1RE1RA_1LA0LE_0RE1LE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46899995). vm_cast_no_check (eq_refl (Some true)). Qed.
