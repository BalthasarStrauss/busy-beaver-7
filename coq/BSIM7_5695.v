(* BSIM7_5695.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39942075400603 ops=36130883 p=12 *)
Lemma bsim_5695_00 : halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_---1RE_1RF0RC_0LA0RB_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36130899). vm_cast_no_check (eq_refl (Some true)). Qed.
