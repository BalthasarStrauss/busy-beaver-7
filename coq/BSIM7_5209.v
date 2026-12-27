(* BSIM7_5209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20874294081203 ops=22228435 p=12 *)
Lemma bsim_5209_00 : halts (TM_from_str "1RB1LD_1RC1RF_1LA0RA_0LC1LE_1LD0LG_0RB0RF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22228451). vm_cast_no_check (eq_refl (Some true)). Qed.
