(* BSIM7_18069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178948275784 ops=20063727 p=12 *)
Lemma bsim_18069_00 : halts (TM_from_str "1RB0LF_1RC0RA_0RD0RB_1RE1RC_1LF---_1LA0LG_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20063743). vm_cast_no_check (eq_refl (Some true)). Qed.
