(* BSIM7_5470.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89061899780609 ops=34660124 p=10 *)
Lemma bsim_5470_00 : halts (TM_from_str "1RB0LE_1RC1LG_0LD0RC_1RA1LD_---1LF_1LG0LD_1LA1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34660140). vm_cast_no_check (eq_refl (Some true)). Qed.
