(* BSIM7_1736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87625368282 ops=25633862 p=12 *)
Lemma bsim_1736_00 : halts (TM_from_str "1RB0RE_1RC1RG_0LD1LA_0LE1RD_0RF1LE_---0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
