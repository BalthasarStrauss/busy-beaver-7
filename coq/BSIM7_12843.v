(* BSIM7_12843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46991003411097 ops=29358455 p=12 *)
Lemma bsim_12843_00 : halts (TM_from_str "1RB1LB_1LC1RG_1RD0LC_0LA0RE_1RB1RF_0RD1LF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29358471). vm_cast_no_check (eq_refl (Some true)). Qed.
