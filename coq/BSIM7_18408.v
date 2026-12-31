(* BSIM7_18408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36584649122 ops=23224725 p=12 *)
Lemma bsim_18408_00 : halts (TM_from_str "1RB0LB_1LC1RD_1RE1RD_0RC1LA_1LF0RD_1LG1LE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23224741). vm_cast_no_check (eq_refl (Some true)). Qed.
