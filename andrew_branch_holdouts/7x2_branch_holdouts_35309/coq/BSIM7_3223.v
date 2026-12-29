(* BSIM7_3223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127210405976 ops=27872208 p=12 *)
Lemma bsim_3223_00 : halts (TM_from_str "1RB0LF_1LC0LG_0RA0LD_0RE1LE_0LB1LA_1RC---_1LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27872224). vm_cast_no_check (eq_refl (Some true)). Qed.
