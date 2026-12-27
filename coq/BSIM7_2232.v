(* BSIM7_2232.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2232) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73299445157 ops=31416205 p=12 *)
Lemma bsim_2232_00 : halts (TM_from_str "1RB1RG_0RC0RD_1LD1LE_1RE1RB_1LF0LC_1RA1LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31416221). vm_cast_no_check (eq_refl (Some true)). Qed.
