(* BSIM7_15697.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19992114054638 ops=27139717 p=12 *)
Lemma bsim_15697_00 : halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1RA0LB_1RA0LD_0RD1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.
