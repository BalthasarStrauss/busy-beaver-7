(* BSIM7_15001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36136680660 ops=26164533 p=12 *)
Lemma bsim_15001_00 : halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_1RD1RA_1RF1LA_0RG1LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164549). vm_cast_no_check (eq_refl (Some true)). Qed.
