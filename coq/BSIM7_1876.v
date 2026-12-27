(* BSIM7_1876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71752816800 ops=27142016 p=12 *)
Lemma bsim_1876_00 : halts (TM_from_str "1RB1LE_0LC1RF_1RD1LC_0RA1RA_1RF0LA_0RG1RD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27142032). vm_cast_no_check (eq_refl (Some true)). Qed.
