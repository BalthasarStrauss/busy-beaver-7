(* BSIM7_17617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91351047984 ops=24840355 p=12 *)
Lemma bsim_17617_00 : halts (TM_from_str "1RB1RE_1LC1RF_1RE1LD_0LC1LG_0LB0RA_1LG1RB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24840371). vm_cast_no_check (eq_refl (Some true)). Qed.
