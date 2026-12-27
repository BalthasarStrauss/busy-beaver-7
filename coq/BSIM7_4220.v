(* BSIM7_4220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141510761344943 ops=28268770 p=12 *)
Lemma bsim_4220_00 : halts (TM_from_str "1RB1RG_0RC1RE_1RD1LA_1LC1RA_0RB1RF_1LA0LF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28268786). vm_cast_no_check (eq_refl (Some true)). Qed.
