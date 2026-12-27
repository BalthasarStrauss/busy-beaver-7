(* BSIM7_5184.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5184) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119114173864228 ops=32505102 p=12 *)
Lemma bsim_5184_00 : halts (TM_from_str "1RB0LF_1LC0LB_1LD0RC_1RE1LA_1RC0RE_1LA0LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32505118). vm_cast_no_check (eq_refl (Some true)). Qed.
