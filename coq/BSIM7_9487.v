(* BSIM7_9487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163588808679 ops=42570279 p=12 *)
Lemma bsim_9487_00 : halts (TM_from_str "1RB1LD_1LC0RG_0LF0RA_0RE---_1LA1LB_1LE1RB_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42570295). vm_cast_no_check (eq_refl (Some true)). Qed.
