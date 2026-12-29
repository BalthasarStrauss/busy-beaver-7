(* BSIM7_2085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21723683876 ops=8439608 p=12 *)
Lemma bsim_2085_00 : halts (TM_from_str "1RB1RF_0LC0LG_1LD0RD_1LE0LG_0RA1LC_0RC0RA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8439624). vm_cast_no_check (eq_refl (Some true)). Qed.
