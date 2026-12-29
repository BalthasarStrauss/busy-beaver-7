(* BSIM7_13971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=251375723828566 ops=22051245 p=12 *)
Lemma bsim_13971_00 : halts (TM_from_str "1RB---_1RC0RE_1RD0RA_1RE0RA_1RF0LF_1LE0LG_0RG1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22051261). vm_cast_no_check (eq_refl (Some true)). Qed.
