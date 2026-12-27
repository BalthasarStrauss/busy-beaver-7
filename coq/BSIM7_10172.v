(* BSIM7_10172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84346921911 ops=36976231 p=12 *)
Lemma bsim_10172_00 : halts (TM_from_str "1RB1RG_0LC1RA_1RF1LD_0LE1RF_1LA1RB_1LF0RC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36976247). vm_cast_no_check (eq_refl (Some true)). Qed.
