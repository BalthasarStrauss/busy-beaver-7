(* BSIM7_13445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737572243960 ops=38928429 p=12 *)
Lemma bsim_13445_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LD0LB_1RE0LG_1RF0LB_0LB0RE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38928445). vm_cast_no_check (eq_refl (Some true)). Qed.
