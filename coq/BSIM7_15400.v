(* BSIM7_15400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115569003705179 ops=22859263 p=9 *)
Lemma bsim_15400_00 : halts (TM_from_str "1RB0RG_0RC1RC_1RD1RC_0LE0RA_1LF1RE_1LB0LE_---0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22859279). vm_cast_no_check (eq_refl (Some true)). Qed.
