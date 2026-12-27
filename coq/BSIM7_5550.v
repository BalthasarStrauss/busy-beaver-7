(* BSIM7_5550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61120788583964 ops=23246182 p=12 *)
Lemma bsim_5550_00 : halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_---0LE_0RA0LF_1LG0RA_1LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23246198). vm_cast_no_check (eq_refl (Some true)). Qed.
