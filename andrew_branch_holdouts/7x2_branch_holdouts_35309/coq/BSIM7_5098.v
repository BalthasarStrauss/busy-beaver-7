(* BSIM7_5098.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5098) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=698665974075191 ops=72287127 p=12 *)
Lemma bsim_5098_00 : halts (TM_from_str "1RB1RG_1LC1LE_1LD1LC_0RB0LD_1RF0RC_1RA0RE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72287143). vm_cast_no_check (eq_refl (Some true)). Qed.
