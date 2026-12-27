(* BSIM7_4948.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4948) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63846484874249 ops=30689909 p=12 *)
Lemma bsim_4948_00 : halts (TM_from_str "1RB---_1RC0RC_1RD0RF_0RE0LE_1LF1LA_0LG0RD_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30689925). vm_cast_no_check (eq_refl (Some true)). Qed.
