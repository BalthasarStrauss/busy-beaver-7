(* BSIM7_14479.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14479) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301652668322 ops=25172760 p=12 *)
Lemma bsim_14479_00 : halts (TM_from_str "1RB1LF_1LC0RA_1LE0RD_1LB0LD_1RF1RD_0RB0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
