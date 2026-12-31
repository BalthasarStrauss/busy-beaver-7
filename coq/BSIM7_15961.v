(* BSIM7_15961.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25010275881223 ops=20926138 p=12 *)
Lemma bsim_15961_00 : halts (TM_from_str "1RB1RE_1RC0RG_1RD0RA_1LC1RB_1LF1RC_0LA0LF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20926154). vm_cast_no_check (eq_refl (Some true)). Qed.
