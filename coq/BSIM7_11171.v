(* BSIM7_11171.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50413293395199 ops=45807620 p=12 *)
Lemma bsim_11171_00 : halts (TM_from_str "1RB1LG_1RC0RB_1RD1RF_1LE1RD_1LA0LD_---0RB_0LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45807636). vm_cast_no_check (eq_refl (Some true)). Qed.
