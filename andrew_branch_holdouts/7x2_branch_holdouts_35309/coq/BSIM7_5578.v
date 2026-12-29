(* BSIM7_5578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060032543 ops=88783915 p=9 *)
Lemma bsim_5578_00 : halts (TM_from_str "1RB1LC_0LA0RE_1LD0RG_1LA1LD_1LG0RF_1LA1RF_---0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783931). vm_cast_no_check (eq_refl (Some true)). Qed.
