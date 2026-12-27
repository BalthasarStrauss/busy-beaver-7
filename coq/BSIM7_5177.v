(* BSIM7_5177.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151801607494156 ops=31675226 p=12 *)
Lemma bsim_5177_00 : halts (TM_from_str "1RB1RA_0LC0RC_1LE0RD_1LB0RE_0RA0LF_0LG0LD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31675242). vm_cast_no_check (eq_refl (Some true)). Qed.
