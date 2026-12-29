(* BSIM7_13478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737597412670 ops=20534692 p=12 *)
Lemma bsim_13478_00 : halts (TM_from_str "1RB1LC_1LA1RE_0LD0LF_0RB1RA_1RC0RB_---1LG_0RG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20534708). vm_cast_no_check (eq_refl (Some true)). Qed.
