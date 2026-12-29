(* BSIM7_14897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66573546512 ops=26099120 p=12 *)
Lemma bsim_14897_00 : halts (TM_from_str "1RB0RD_0LC1RA_1RA1LC_1RE1LE_0LF0RG_1LD1LA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26099136). vm_cast_no_check (eq_refl (Some true)). Qed.
