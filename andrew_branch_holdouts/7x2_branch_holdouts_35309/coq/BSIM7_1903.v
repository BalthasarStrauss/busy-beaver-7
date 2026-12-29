(* BSIM7_1903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3574294400773 ops=7460316 p=12 *)
Lemma bsim_1903_00 : halts (TM_from_str "1RB1LE_0RC0RB_0LD1LA_1RE0RF_1LD0LC_1LG1LE_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7460332). vm_cast_no_check (eq_refl (Some true)). Qed.
