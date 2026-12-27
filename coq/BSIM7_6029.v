(* BSIM7_6029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155601171323086 ops=37098529 p=10 *)
Lemma bsim_6029_00 : halts (TM_from_str "1RB1RC_1LA0RA_0LD0RC_1LE0RE_0LB1LF_1LD0LG_1LF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37098545). vm_cast_no_check (eq_refl (Some true)). Qed.
