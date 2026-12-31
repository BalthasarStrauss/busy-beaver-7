(* BSIM7_17111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22799742593111 ops=23697256 p=12 *)
Lemma bsim_17111_00 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0LA_1LA1RB_1LC0LE_1LD0RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23697272). vm_cast_no_check (eq_refl (Some true)). Qed.
