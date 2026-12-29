(* BSIM7_12498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61018162466817 ops=28896277 p=7 *)
Lemma bsim_12498_00 : halts (TM_from_str "1RB1RF_1RC0LB_1RD0RF_1LE0LC_1RG1LB_0RE0RD_---0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28896293). vm_cast_no_check (eq_refl (Some true)). Qed.
