(* BSIM7_6165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86444275175 ops=94596603 p=4 *)
Lemma bsim_6165_00 : halts (TM_from_str "1RB1LF_1RC1RF_1LD0RB_1LB0LE_0LC0LD_1RE1LG_---0LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 94596619). vm_cast_no_check (eq_refl (Some true)). Qed.
