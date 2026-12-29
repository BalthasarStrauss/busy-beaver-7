(* BSIM7_6562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37403809294 ops=110457110 p=12 *)
Lemma bsim_6562_00 : halts (TM_from_str "1RB0LF_1LC1RF_0RF1LD_0LE1LB_1RA0LG_0RA1RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 110457126). vm_cast_no_check (eq_refl (Some true)). Qed.
