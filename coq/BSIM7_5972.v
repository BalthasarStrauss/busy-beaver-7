(* BSIM7_5972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34359755427 ops=29187365 p=12 *)
Lemma bsim_5972_00 : halts (TM_from_str "1RB0LC_1RC---_0LD0RG_1LG0RE_1RF0RA_1LA1RE_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29187381). vm_cast_no_check (eq_refl (Some true)). Qed.
