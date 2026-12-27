(* BSIM7_6478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10393302283322 ops=20137271 p=12 *)
Lemma bsim_6478_00 : halts (TM_from_str "1RB---_1LC1RE_0LD1LC_0RA0LC_0RC1RF_0RG1LB_0RB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20137287). vm_cast_no_check (eq_refl (Some true)). Qed.
