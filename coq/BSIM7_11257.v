(* BSIM7_11257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31089549438 ops=46734961 p=12 *)
Lemma bsim_11257_00 : halts (TM_from_str "1RB1RD_1RC0LG_1LD1RA_1LA0LE_1LF0LB_1LC1LC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46734977). vm_cast_no_check (eq_refl (Some true)). Qed.
