(* BSIM7_2221.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2221) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200839107453310 ops=31288747 p=12 *)
Lemma bsim_2221_00 : halts (TM_from_str "1RB0LC_1RC1LD_1LB0RE_0LA0RA_0LA0RF_1RD1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31288763). vm_cast_no_check (eq_refl (Some true)). Qed.
