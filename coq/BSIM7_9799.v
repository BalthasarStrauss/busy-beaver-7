(* BSIM7_9799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29466814373 ops=42967402 p=12 *)
Lemma bsim_9799_00 : halts (TM_from_str "1RB1LD_1LB1RC_1LA0RB_0RE---_1LC1LF_0RG0LE_1LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42967418). vm_cast_no_check (eq_refl (Some true)). Qed.
