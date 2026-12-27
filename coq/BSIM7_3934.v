(* BSIM7_3934.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34223498531645 ops=24478999 p=12 *)
Lemma bsim_3934_00 : halts (TM_from_str "1RB1RE_1LC1RE_1LD0LC_1RB0RF_0RD1RG_1RD0LA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24479015). vm_cast_no_check (eq_refl (Some true)). Qed.
