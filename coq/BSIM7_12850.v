(* BSIM7_12850.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4097193940314 ops=30097539 p=8 *)
Lemma bsim_12850_00 : halts (TM_from_str "1RB0LG_1RC0RB_1LD1LE_0LA0LC_0RF1RF_1RC0RA_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30097555). vm_cast_no_check (eq_refl (Some true)). Qed.
