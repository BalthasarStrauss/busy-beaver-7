(* BSIM7_15498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54681295757 ops=26550452 p=6 *)
Lemma bsim_15498_00 : halts (TM_from_str "1RB---_1LC0RE_0LD1LD_1RB0LB_0RD0RF_1LE1RG_0RG0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26550468). vm_cast_no_check (eq_refl (Some true)). Qed.
