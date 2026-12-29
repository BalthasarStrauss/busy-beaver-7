(* BSIM7_4069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30099276961116 ops=42839549 p=8 *)
Lemma bsim_4069_00 : halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0LA_1LA1LF_0LG1RC_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42839565). vm_cast_no_check (eq_refl (Some true)). Qed.
