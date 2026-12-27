(* BSIM7_4320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67547750259524 ops=26803983 p=12 *)
Lemma bsim_4320_00 : halts (TM_from_str "1RB1LF_1LC0RE_1LD0LB_1LA0RE_1RB0RE_0LB1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26803999). vm_cast_no_check (eq_refl (Some true)). Qed.
