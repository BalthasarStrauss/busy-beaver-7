(* BSIM7_4924.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19992114054639 ops=27139717 p=12 *)
Lemma bsim_4924_00 : halts (TM_from_str "1RB0RE_1LC0RF_0LG0LD_1RE0LB_1RB---_1RA0LF_0RF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.
