(* BSIM7_7424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37770485034 ops=21605185 p=12 *)
Lemma bsim_7424_00 : halts (TM_from_str "1RB1RF_1LC1RA_0LD1LC_1RE0LF_1LA1RF_0RA1LG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21605201). vm_cast_no_check (eq_refl (Some true)). Qed.
