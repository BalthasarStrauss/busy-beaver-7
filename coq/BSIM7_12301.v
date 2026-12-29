(* BSIM7_12301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12409295246199 ops=26155247 p=12 *)
Lemma bsim_12301_00 : halts (TM_from_str "1RB0RG_1LC1RF_0RD0LC_1LB1RE_---1RF_1LA1LD_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26155263). vm_cast_no_check (eq_refl (Some true)). Qed.
