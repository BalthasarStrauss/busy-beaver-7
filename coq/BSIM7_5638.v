(* BSIM7_5638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78839098697432 ops=34858763 p=12 *)
Lemma bsim_5638_00 : halts (TM_from_str "1RB1LB_1LC0LA_1LD1LA_1LE1RF_1RD---_0LA0RG_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34858779). vm_cast_no_check (eq_refl (Some true)). Qed.
