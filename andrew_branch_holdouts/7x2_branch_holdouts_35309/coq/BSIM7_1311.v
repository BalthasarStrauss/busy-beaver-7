(* BSIM7_1311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=294121689666 ops=2392257 p=12 *)
Lemma bsim_1311_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_0LF0LC_1LA0RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2392273). vm_cast_no_check (eq_refl (Some true)). Qed.
