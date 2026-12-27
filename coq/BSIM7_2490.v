(* BSIM7_2490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672578464933 ops=34342108 p=7 *)
Lemma bsim_2490_00 : halts (TM_from_str "1RB0LF_0LC1RE_1LE0LD_1LA0RD_0RC1LD_0LE1LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
