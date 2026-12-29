(* BSIM7_15074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41786256415475 ops=25942334 p=10 *)
Lemma bsim_15074_00 : halts (TM_from_str "1RB1LD_0LC0RF_1LA0RD_1LE1LA_0LB1LG_0RA0RF_1LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25942350). vm_cast_no_check (eq_refl (Some true)). Qed.
