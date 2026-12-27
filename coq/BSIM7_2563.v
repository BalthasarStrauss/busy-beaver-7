(* BSIM7_2563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43265067629642 ops=24196310 p=12 *)
Lemma bsim_2563_00 : halts (TM_from_str "1RB0LD_0RC0RA_0RD1LG_1LE1RC_1LF---_1RA0LG_0LC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24196326). vm_cast_no_check (eq_refl (Some true)). Qed.
