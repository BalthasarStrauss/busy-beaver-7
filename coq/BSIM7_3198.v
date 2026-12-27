(* BSIM7_3198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54601076283842 ops=23663520 p=12 *)
Lemma bsim_3198_00 : halts (TM_from_str "1RB0RE_0RC1RC_1LD0RF_0LA0LD_1LA0LC_0RE0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23663536). vm_cast_no_check (eq_refl (Some true)). Qed.
