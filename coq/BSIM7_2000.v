(* BSIM7_2000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25000385408804 ops=28866288 p=12 *)
Lemma bsim_2000_00 : halts (TM_from_str "1RB1RA_1LC0RA_1RA0RD_---1LE_1LF0LB_0RE1LG_1LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28866304). vm_cast_no_check (eq_refl (Some true)). Qed.
