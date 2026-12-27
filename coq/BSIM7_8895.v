(* BSIM7_8895.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42364807796491 ops=40963927 p=12 *)
Lemma bsim_8895_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RD1LE_1LG0LB_1RE---_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40963943). vm_cast_no_check (eq_refl (Some true)). Qed.
