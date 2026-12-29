(* BSIM7_15171.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72292655453 ops=26182038 p=12 *)
Lemma bsim_15171_00 : halts (TM_from_str "1RB0RD_1RC---_1LC0RA_1LE1RF_1LF1LG_0LA1LG_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26182054). vm_cast_no_check (eq_refl (Some true)). Qed.
