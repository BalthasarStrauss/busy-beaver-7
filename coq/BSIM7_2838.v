(* BSIM7_2838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66471569819438 ops=35656049 p=9 *)
Lemma bsim_2838_00 : halts (TM_from_str "1RB1LF_1LB0LC_1RD0LD_0LE1LA_1RB1RF_0RG---_0RB0RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35656065). vm_cast_no_check (eq_refl (Some true)). Qed.
