(* BSIM7_1706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91733173479 ops=25300829 p=12 *)
Lemma bsim_1706_00 : halts (TM_from_str "1RB1RG_1RC0LD_0LD1RF_0LB1LE_1LB0LC_0RA1RB_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25300845). vm_cast_no_check (eq_refl (Some true)). Qed.
