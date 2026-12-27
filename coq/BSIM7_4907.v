(* BSIM7_4907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67548099993018 ops=25463248 p=12 *)
Lemma bsim_4907_00 : halts (TM_from_str "1RB1LF_1LC1RE_1RE1LD_0LE---_1LA0RC_0LG0LB_0LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25463264). vm_cast_no_check (eq_refl (Some true)). Qed.
