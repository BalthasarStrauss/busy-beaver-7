(* BSIM7_11662.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=364321589772745 ops=47510209 p=12 *)
Lemma bsim_11662_00 : halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA1LG_0LC1RF_0RE0RF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47510225). vm_cast_no_check (eq_refl (Some true)). Qed.
