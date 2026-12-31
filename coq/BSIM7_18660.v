(* BSIM7_18660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17362197063 ops=20581605 p=8 *)
Lemma bsim_18660_00 : halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_0RD0LB_0LF1RA_---0RA_1LF0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20581621). vm_cast_no_check (eq_refl (Some true)). Qed.
