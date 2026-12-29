(* BSIM7_12424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100830013238082 ops=20594310 p=12 *)
Lemma bsim_12424_00 : halts (TM_from_str "1RB1RC_1RC1RB_0RD1RE_0LE0RA_1LF0RG_1RA0LF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20594326). vm_cast_no_check (eq_refl (Some true)). Qed.
