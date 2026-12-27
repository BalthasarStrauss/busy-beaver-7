(* BSIM7_7481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74872475663130 ops=23006123 p=12 *)
Lemma bsim_7481_00 : halts (TM_from_str "1RB0RA_1LC0LG_1LF0RD_0RD1LE_0LB---_1RA1LG_1LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23006139). vm_cast_no_check (eq_refl (Some true)). Qed.
