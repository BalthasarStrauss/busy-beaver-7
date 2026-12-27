(* BSIM7_11104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74787925270 ops=32425225 p=12 *)
Lemma bsim_11104_00 : halts (TM_from_str "1RB1RG_1LC0LE_0LB0LD_1RE1LD_0LF1RA_---0RA_0RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425241). vm_cast_no_check (eq_refl (Some true)). Qed.
