(* BSIM7_2481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=197461187571739 ops=34214225 p=12 *)
Lemma bsim_2481_00 : halts (TM_from_str "1RB1LB_1RC1LF_1LD0RC_0LA0LE_---1LC_1LC1LG_0LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34214241). vm_cast_no_check (eq_refl (Some true)). Qed.
