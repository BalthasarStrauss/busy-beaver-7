(* BSIM7_14060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41700325880441 ops=22244972 p=12 *)
Lemma bsim_14060_00 : halts (TM_from_str "1RB0LF_1RC0LB_0RD0RG_1LE1RF_1LB0RA_1RA1LB_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22244988). vm_cast_no_check (eq_refl (Some true)). Qed.
