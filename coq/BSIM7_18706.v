(* BSIM7_18706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25001080051864 ops=24330720 p=8 *)
Lemma bsim_18706_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA0LE_1RA1LE_0LC0RD_1LB1RG_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24330736). vm_cast_no_check (eq_refl (Some true)). Qed.
