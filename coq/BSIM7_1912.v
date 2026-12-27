(* BSIM7_1912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1359338023511 ops=27676905 p=4 *)
Lemma bsim_1912_00 : halts (TM_from_str "1RB1RF_1RC0RB_1LD0RA_0LE0LC_0LA1LE_0LD0RG_1LD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 27676921). vm_cast_no_check (eq_refl (Some true)). Qed.
