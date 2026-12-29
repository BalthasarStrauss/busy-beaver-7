(* BSIM7_13404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5076739539423 ops=32366884 p=12 *)
Lemma bsim_13404_00 : halts (TM_from_str "1RB1LG_1LC0RD_1LA0LB_1RB0RE_1RF0RB_0RA1RD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32366900). vm_cast_no_check (eq_refl (Some true)). Qed.
