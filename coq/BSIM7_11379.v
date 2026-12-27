(* BSIM7_11379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180704096698917 ops=47129157 p=12 *)
Lemma bsim_11379_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE0LF_1LA0LD_0LB0LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47129173). vm_cast_no_check (eq_refl (Some true)). Qed.
