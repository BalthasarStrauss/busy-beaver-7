(* BSIM7_4024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43796416649 ops=39953080 p=12 *)
Lemma bsim_4024_00 : halts (TM_from_str "1RB0RG_1RC1RE_0LD---_0LE1LD_1RA0RF_1LA1RF_0LG1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39953096). vm_cast_no_check (eq_refl (Some true)). Qed.
