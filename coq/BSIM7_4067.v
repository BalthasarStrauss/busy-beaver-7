(* BSIM7_4067.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4067) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106695052624 ops=27118751 p=12 *)
Lemma bsim_4067_00 : halts (TM_from_str "1RB1RE_0RC0RA_1RD1LC_1LC1LA_---1RF_1RD0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27118767). vm_cast_no_check (eq_refl (Some true)). Qed.
