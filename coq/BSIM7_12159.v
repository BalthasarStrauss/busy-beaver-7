(* BSIM7_12159.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102489180504757 ops=30020689 p=12 *)
Lemma bsim_12159_00 : halts (TM_from_str "1RB1RA_1LC1RG_1LE0LD_1LC0LA_0LF---_0LG1RF_1LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30020705). vm_cast_no_check (eq_refl (Some true)). Qed.
