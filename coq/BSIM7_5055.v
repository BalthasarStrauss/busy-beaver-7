(* BSIM7_5055.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5055) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65395056415992 ops=32946897 p=10 *)
Lemma bsim_5055_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0RD_1LE1LB_1LA---_0LG0RG_0LA0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32946913). vm_cast_no_check (eq_refl (Some true)). Qed.
