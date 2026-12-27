(* BSIM7_8492.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29322853397929 ops=40132238 p=12 *)
Lemma bsim_8492_00 : halts (TM_from_str "1RB0RB_0LC1LC_1LD1LB_1RE0LC_1LA1RF_1RG0RE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40132254). vm_cast_no_check (eq_refl (Some true)). Qed.
