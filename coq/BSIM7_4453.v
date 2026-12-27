(* BSIM7_4453.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=185614262334 ops=27725571 p=9 *)
Lemma bsim_4453_00 : halts (TM_from_str "1RB0RE_0RC1LA_1RD0LE_1LB1RF_1LC0LE_0RG---_0RB1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27725587). vm_cast_no_check (eq_refl (Some true)). Qed.
