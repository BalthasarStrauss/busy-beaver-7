(* BSIM7_3523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=185578425466 ops=27725571 p=9 *)
Lemma bsim_3523_00 : halts (TM_from_str "1RB1LB_0RC0LE_1RD0LE_1LA1RF_1LC0LE_0RG---_0RB0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27725587). vm_cast_no_check (eq_refl (Some true)). Qed.
