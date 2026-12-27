(* BSIM7_4254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=185542836228048 ops=33550410 p=12 *)
Lemma bsim_4254_00 : halts (TM_from_str "1RB1LC_0RC---_1RD0LD_1LE1RG_1RD0LF_1LA1RF_1LE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33550426). vm_cast_no_check (eq_refl (Some true)). Qed.
