(* BSIM7_13325.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3719145996794 ops=23194912 p=12 *)
Lemma bsim_13325_00 : halts (TM_from_str "1RB1RG_1RC0RA_1RD1RA_1LE1LF_0RC0LD_1RF1LE_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23194928). vm_cast_no_check (eq_refl (Some true)). Qed.
