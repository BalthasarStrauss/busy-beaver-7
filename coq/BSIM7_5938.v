(* BSIM7_5938.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39000777151218 ops=23663520 p=12 *)
Lemma bsim_5938_00 : halts (TM_from_str "1RB1RE_0RC1LD_1LD0RF_0LA0LD_1RC0LB_1RE0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23663536). vm_cast_no_check (eq_refl (Some true)). Qed.
