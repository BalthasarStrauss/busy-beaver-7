(* BSIM7_15541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81333809312 ops=20402362 p=12 *)
Lemma bsim_15541_00 : halts (TM_from_str "1RB0LC_1LC1RE_1RE1LD_1LB0LC_1LG1RF_1RA0RB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20402378). vm_cast_no_check (eq_refl (Some true)). Qed.
