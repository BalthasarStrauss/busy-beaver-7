(* BSIM7_14386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49178264049 ops=25022299 p=6 *)
Lemma bsim_14386_00 : halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_1LB1RE_1RF0RA_1LC0RG_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25022315). vm_cast_no_check (eq_refl (Some true)). Qed.
