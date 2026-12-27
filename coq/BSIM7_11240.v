(* BSIM7_11240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=346987040471192 ops=46675353 p=9 *)
Lemma bsim_11240_00 : halts (TM_from_str "1RB1RA_1RC0RA_1LD0LF_1RF0LE_0LC0LE_0RB1RG_1RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46675369). vm_cast_no_check (eq_refl (Some true)). Qed.
