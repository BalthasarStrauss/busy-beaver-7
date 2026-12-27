(* BSIM7_5301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89391521462057 ops=33599732 p=12 *)
Lemma bsim_5301_00 : halts (TM_from_str "1RB0RA_0LC0LE_0LD1LC_1RA0LF_---0RD_0RC1LG_0LG1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33599748). vm_cast_no_check (eq_refl (Some true)). Qed.
