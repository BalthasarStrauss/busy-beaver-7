(* BSIM7_17344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=609115627330 ops=23505815 p=8 *)
Lemma bsim_17344_00 : halts (TM_from_str "1RB0LC_1LA0RG_1LD0LC_0LE0LB_1LF1RC_1LG---_1RB1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23505831). vm_cast_no_check (eq_refl (Some true)). Qed.
