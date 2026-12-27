(* BSIM7_11010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22213041548200 ops=20589546 p=10 *)
Lemma bsim_11010_00 : halts (TM_from_str "1RB1LF_1RC0RE_0RD1RA_1LE1RG_0RA0RD_0LA0LF_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20589562). vm_cast_no_check (eq_refl (Some true)). Qed.
