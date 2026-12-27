(* BSIM7_9532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571963198238 ops=42645273 p=12 *)
Lemma bsim_9532_00 : halts (TM_from_str "1RB0LC_0LC0LB_1RD1LB_1RE0LG_1RF1RD_1LA0RD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42645289). vm_cast_no_check (eq_refl (Some true)). Qed.
