(* BSIM7_1808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34836106180948 ops=26385119 p=10 *)
Lemma bsim_1808_00 : halts (TM_from_str "1RB1RF_1LC1LD_0RA0LC_---1LE_1LB0RG_0LG1RE_1RD1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26385135). vm_cast_no_check (eq_refl (Some true)). Qed.
