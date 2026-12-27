(* BSIM7_10227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78191139414429 ops=43836519 p=12 *)
Lemma bsim_10227_00 : halts (TM_from_str "1RB0RA_1LC0RG_1RD0LD_1LB0RE_1RA1RF_0RD1LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43836535). vm_cast_no_check (eq_refl (Some true)). Qed.
