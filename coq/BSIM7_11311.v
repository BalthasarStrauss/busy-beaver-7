(* BSIM7_11311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=212175296039054 ops=46821721 p=8 *)
Lemma bsim_11311_00 : halts (TM_from_str "1RB1RG_0RC1LD_1LD0RE_0LE1LE_1RA0RF_0LB0LD_---0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
