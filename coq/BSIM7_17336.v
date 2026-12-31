(* BSIM7_17336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47004916024299 ops=22757232 p=12 *)
Lemma bsim_17336_00 : halts (TM_from_str "1RB---_1RC1LB_1LD1RG_0RF0LE_0LC1LE_0RA0LD_1RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22757248). vm_cast_no_check (eq_refl (Some true)). Qed.
