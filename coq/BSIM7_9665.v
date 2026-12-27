(* BSIM7_9665.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9665) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38356143005383 ops=30865506 p=12 *)
Lemma bsim_9665_00 : halts (TM_from_str "1RB0LE_0RC1RF_1LD0RG_0LD0LE_1LA1LE_1RF0RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30865522). vm_cast_no_check (eq_refl (Some true)). Qed.
