(* BSIM7_14447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24828497077873 ops=23369526 p=8 *)
Lemma bsim_14447_00 : halts (TM_from_str "1RB0LD_0RC---_1RD1RF_1RE0LA_1LD0RD_1RG0RF_1LA1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23369542). vm_cast_no_check (eq_refl (Some true)). Qed.
