(* BSIM7_3331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127706672224373 ops=38059051 p=12 *)
Lemma bsim_3331_00 : halts (TM_from_str "1RB1LD_1LC---_1RE1RA_1RC1LE_1RF0LE_1RG0RD_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38059067). vm_cast_no_check (eq_refl (Some true)). Qed.
