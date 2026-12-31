(* BSIM7_16483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38973452318722 ops=21985489 p=12 *)
Lemma bsim_16483_00 : halts (TM_from_str "1RB1LD_1LB0LC_1LD1LE_1LA1LG_1RF0LF_0RC0RF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21985505). vm_cast_no_check (eq_refl (Some true)). Qed.
