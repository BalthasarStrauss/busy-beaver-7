(* BSIM7_11708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61897473986366 ops=22757232 p=12 *)
Lemma bsim_11708_00 : halts (TM_from_str "1RB1LG_0LC0RF_0LF0LD_1LE---_1LA1RE_0RA1RF_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22757248). vm_cast_no_check (eq_refl (Some true)). Qed.
