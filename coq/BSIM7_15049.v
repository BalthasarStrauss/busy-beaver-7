(* BSIM7_15049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36584654014 ops=23224725 p=12 *)
Lemma bsim_15049_00 : halts (TM_from_str "1RB0LB_1LC1RD_1RE1RD_0RC1LA_1LF0RD_0LG1LE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23224741). vm_cast_no_check (eq_refl (Some true)). Qed.
