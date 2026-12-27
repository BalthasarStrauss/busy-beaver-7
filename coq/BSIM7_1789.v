(* BSIM7_1789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=291691571464571 ops=26203267 p=10 *)
Lemma bsim_1789_00 : halts (TM_from_str "1RB1RG_1RC1LD_1LD0RF_0RC0LE_1RF0LB_0LA0RA_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26203283). vm_cast_no_check (eq_refl (Some true)). Qed.
