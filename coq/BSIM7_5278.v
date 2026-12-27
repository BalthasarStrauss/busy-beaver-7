(* BSIM7_5278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672578464929 ops=31518093 p=7 *)
Lemma bsim_5278_00 : halts (TM_from_str "1RB0LF_1RC1RC_0RD1LG_1LC0LE_1LA---_0LC1LE_1LA0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.
