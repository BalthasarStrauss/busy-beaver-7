(* BSIM7_6900.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6900) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71639912712 ops=33726124 p=12 *)
Lemma bsim_6900_00 : halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_0LE1LB_1RD1RA_1LA1RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33726140). vm_cast_no_check (eq_refl (Some true)). Qed.
