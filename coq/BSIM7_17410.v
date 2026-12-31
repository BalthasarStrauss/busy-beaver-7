(* BSIM7_17410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40696602228659 ops=23060588 p=12 *)
Lemma bsim_17410_00 : halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RE1RG_1LF0LB_---1LB_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23060604). vm_cast_no_check (eq_refl (Some true)). Qed.
