(* BSIM7_2238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20332193764 ops=11537105 p=10 *)
Lemma bsim_2238_00 : halts (TM_from_str "1RB0LD_1RC1RA_1RD0RC_0RE1LA_0LF1RG_1LD---_0RC1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 11537121). vm_cast_no_check (eq_refl (Some true)). Qed.
