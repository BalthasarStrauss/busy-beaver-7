(* BSIM7_11822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106695076776 ops=27118751 p=12 *)
Lemma bsim_11822_00 : halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LE1LA_0RF1LE_1RA1LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27118767). vm_cast_no_check (eq_refl (Some true)). Qed.
