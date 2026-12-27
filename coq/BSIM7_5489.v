(* BSIM7_5489.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5489) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45318801104936 ops=34917768 p=12 *)
Lemma bsim_5489_00 : halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1LB0LA_1LD0RF_0LD1RG_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34917784). vm_cast_no_check (eq_refl (Some true)). Qed.
