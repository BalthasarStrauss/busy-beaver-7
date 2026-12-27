(* BSIM7_11199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145047016229 ops=46546609 p=12 *)
Lemma bsim_11199_00 : halts (TM_from_str "1RB0LE_1RC1LB_0RD1RE_1LD0LB_1RE0RF_1RG0RD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546625). vm_cast_no_check (eq_refl (Some true)). Qed.
