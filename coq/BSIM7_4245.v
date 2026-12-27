(* BSIM7_4245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99931379316543 ops=31736826 p=12 *)
Lemma bsim_4245_00 : halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_1RE1LG_1LB1RG_1LD1LA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31736842). vm_cast_no_check (eq_refl (Some true)). Qed.
