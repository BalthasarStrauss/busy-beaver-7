(* BSIM7_1620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49178264049 ops=25022299 p=6 *)
Lemma bsim_1620_00 : halts (TM_from_str "1RB0RF_1LC0RG_0RD0LC_1LE1RA_1LC1RF_1RE0RE_---0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25022315). vm_cast_no_check (eq_refl (Some true)). Qed.
