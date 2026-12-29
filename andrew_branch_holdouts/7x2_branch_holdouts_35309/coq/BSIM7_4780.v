(* BSIM7_4780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117594494261 ops=59624911 p=6 *)
Lemma bsim_4780_00 : halts (TM_from_str "1RB---_1RC0LD_1LD0RG_1RC1LE_1LB1LF_0LB1LG_1LA0RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 59624927). vm_cast_no_check (eq_refl (Some true)). Qed.
