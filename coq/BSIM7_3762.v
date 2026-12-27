(* BSIM7_3762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98739133809051 ops=33918434 p=12 *)
Lemma bsim_3762_00 : halts (TM_from_str "1RB1LG_1LB0LC_1LD0LE_1RE1LA_0RF0RE_0LA0RC_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33918450). vm_cast_no_check (eq_refl (Some true)). Qed.
