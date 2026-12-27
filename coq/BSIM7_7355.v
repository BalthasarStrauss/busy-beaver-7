(* BSIM7_7355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12497799663823 ops=20643327 p=12 *)
Lemma bsim_7355_00 : halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_---1LE_1LA0LB_1RA1LG_1LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20643343). vm_cast_no_check (eq_refl (Some true)). Qed.
