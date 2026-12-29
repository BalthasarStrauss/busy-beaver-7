(* BSIM7_11683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790807215810 ops=20752367 p=12 *)
Lemma bsim_11683_00 : halts (TM_from_str "1RB0LC_1LC0RB_1LE0RD_---0RE_1LF1LE_0LG1LA_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20752383). vm_cast_no_check (eq_refl (Some true)). Qed.
