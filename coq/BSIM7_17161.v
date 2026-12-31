(* BSIM7_17161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101278945882950 ops=23846125 p=10 *)
Lemma bsim_17161_00 : halts (TM_from_str "1RB---_1RC0LC_0RD1LD_1RE0LD_1RF1RA_0RG1RE_1LG1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23846141). vm_cast_no_check (eq_refl (Some true)). Qed.
