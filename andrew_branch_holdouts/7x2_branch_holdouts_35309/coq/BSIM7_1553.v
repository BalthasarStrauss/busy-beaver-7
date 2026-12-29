(* BSIM7_1553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=442745801701 ops=2925937 p=10 *)
Lemma bsim_1553_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD1LD_1LE0RG_1LA0LB_1RB0RF_1LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 2925953). vm_cast_no_check (eq_refl (Some true)). Qed.
