(* BSIM7_2270.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2270) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=253703161762097 ops=31790226 p=9 *)
Lemma bsim_2270_00 : halts (TM_from_str "1RB0RA_1LC0RG_1RA1LD_0LE1LC_0LF1RE_0LC1RC_---1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 31790242). vm_cast_no_check (eq_refl (Some true)). Qed.
