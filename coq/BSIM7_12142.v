(* BSIM7_12142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120740420150111 ops=28113217 p=12 *)
Lemma bsim_12142_00 : halts (TM_from_str "1RB1RA_0RC1RD_0LD0RF_1LE0RG_1RF0LE_1RA0LB_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28113233). vm_cast_no_check (eq_refl (Some true)). Qed.
