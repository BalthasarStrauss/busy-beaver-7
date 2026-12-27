(* BSIM7_9676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1174042959980 ops=31770647 p=4 *)
Lemma bsim_9676_00 : halts (TM_from_str "1RB0LG_1RC1RE_1RD0LF_0LB0RD_1LF---_1LD1LA_0LF1LC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 31770663). vm_cast_no_check (eq_refl (Some true)). Qed.
