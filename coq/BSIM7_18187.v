(* BSIM7_18187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72181714256596 ops=21418897 p=7 *)
Lemma bsim_18187_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1RB0LG_0RF---_0RA1RF_0LD0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21418913). vm_cast_no_check (eq_refl (Some true)). Qed.
