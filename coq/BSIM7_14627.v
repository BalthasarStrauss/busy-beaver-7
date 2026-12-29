(* BSIM7_14627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735464284142 ops=25522851 p=12 *)
Lemma bsim_14627_00 : halts (TM_from_str "1RB1LE_1LC1RG_1RD0LB_0RA0LA_0RF1RF_1RC0RF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25522867). vm_cast_no_check (eq_refl (Some true)). Qed.
