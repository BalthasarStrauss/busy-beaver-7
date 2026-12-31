(* BSIM7_15562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25634361475788 ops=22901837 p=12 *)
Lemma bsim_15562_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LD0LB_1LA0RD_0LF0LA_0RA0LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22901853). vm_cast_no_check (eq_refl (Some true)). Qed.
