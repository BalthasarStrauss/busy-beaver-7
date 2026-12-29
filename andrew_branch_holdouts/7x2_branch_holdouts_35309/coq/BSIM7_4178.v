(* BSIM7_4178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73804723219 ops=47740429 p=12 *)
Lemma bsim_4178_00 : halts (TM_from_str "1RB1RA_1RC1LF_1RD0LG_1LE0RA_---1LB_1LE1LC_1RD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47740445). vm_cast_no_check (eq_refl (Some true)). Qed.
