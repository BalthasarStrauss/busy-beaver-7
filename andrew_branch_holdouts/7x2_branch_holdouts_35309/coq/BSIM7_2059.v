(* BSIM7_2059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3955453264088 ops=8254009 p=12 *)
Lemma bsim_2059_00 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RB0RG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8254025). vm_cast_no_check (eq_refl (Some true)). Qed.
