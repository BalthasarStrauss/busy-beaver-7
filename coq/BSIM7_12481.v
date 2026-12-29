(* BSIM7_12481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131451658227 ops=26740772 p=12 *)
Lemma bsim_12481_00 : halts (TM_from_str "1RB0LF_0LC0RC_0RE1RD_1LD1LE_1RA0LB_---0LG_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26740788). vm_cast_no_check (eq_refl (Some true)). Qed.
