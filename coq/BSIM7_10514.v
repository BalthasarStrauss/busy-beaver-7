(* BSIM7_10514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195204424816906 ops=44784533 p=12 *)
Lemma bsim_10514_00 : halts (TM_from_str "1RB1LG_0RC0RF_0LD0RA_0LE1RF_1LA1LF_0RA0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44784549). vm_cast_no_check (eq_refl (Some true)). Qed.
