(* BSIM7_18231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39177869178 ops=22278042 p=12 *)
Lemma bsim_18231_00 : halts (TM_from_str "1RB1RA_1LC1RC_1LE1LD_1LC1RF_1RA1LG_---0RB_0LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22278058). vm_cast_no_check (eq_refl (Some true)). Qed.
