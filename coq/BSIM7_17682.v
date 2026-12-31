(* BSIM7_17682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123283206238 ops=24882514 p=10 *)
Lemma bsim_17682_00 : halts (TM_from_str "1RB1LG_0LC0RF_1LD1RC_1RD0LE_1LA1LE_1RA1LA_---0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24882530). vm_cast_no_check (eq_refl (Some true)). Qed.
