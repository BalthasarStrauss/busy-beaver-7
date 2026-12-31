(* BSIM7_15635.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15635) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54339641846 ops=26949178 p=12 *)
Lemma bsim_15635_00 : halts (TM_from_str "1RB1LD_1RC0RE_1RD0RG_0RE0LA_1LF0LB_0LB---_1RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26949194). vm_cast_no_check (eq_refl (Some true)). Qed.
