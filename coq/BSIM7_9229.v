(* BSIM7_9229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90154741864 ops=41513044 p=12 *)
Lemma bsim_9229_00 : halts (TM_from_str "1RB1LE_1LC0RA_1LF0LD_1LA1LD_0RF1LC_---1RG_0LB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41513060). vm_cast_no_check (eq_refl (Some true)). Qed.
