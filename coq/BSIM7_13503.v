(* BSIM7_13503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130160127682993 ops=23187186 p=12 *)
Lemma bsim_13503_00 : halts (TM_from_str "1RB0LA_0RC1RE_1LC1RD_0RF0LB_1LA0RG_1RA0RB_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23187202). vm_cast_no_check (eq_refl (Some true)). Qed.
