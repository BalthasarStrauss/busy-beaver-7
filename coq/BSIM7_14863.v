(* BSIM7_14863.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53714995572657 ops=22802444 p=12 *)
Lemma bsim_14863_00 : halts (TM_from_str "1RB0RF_1RC0RC_0RD1RA_1RE1LB_1LF1RG_1RA0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22802460). vm_cast_no_check (eq_refl (Some true)). Qed.
