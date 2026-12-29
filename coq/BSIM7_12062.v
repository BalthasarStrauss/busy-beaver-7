(* BSIM7_12062.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12062) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=311874771635301 ops=36300491 p=8 *)
Lemma bsim_12062_00 : halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_0RA0RF_1LF0RG_1LC0LB_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36300507). vm_cast_no_check (eq_refl (Some true)). Qed.
