(* BSIM7_17885.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17885) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138693872766138 ops=25085744 p=7 *)
Lemma bsim_17885_00 : halts (TM_from_str "1RB0LA_1LC0RC_---1LD_1RE1LG_1RG1RF_1LA1RD_1RA0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25085760). vm_cast_no_check (eq_refl (Some true)). Qed.
