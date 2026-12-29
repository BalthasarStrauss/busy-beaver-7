(* BSIM7_15163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46834674944806 ops=25717960 p=12 *)
Lemma bsim_15163_00 : halts (TM_from_str "1RB0RC_1RC0RB_0LD1LE_1LF0RE_1LC1LG_1LA0LC_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25717976). vm_cast_no_check (eq_refl (Some true)). Qed.
