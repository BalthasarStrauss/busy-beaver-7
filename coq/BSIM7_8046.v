(* BSIM7_8046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50806251525 ops=28928230 p=12 *)
Lemma bsim_8046_00 : halts (TM_from_str "1RB1LF_1RC1RF_1LD0RB_0LG1LE_---0LA_1RB1RD_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28928246). vm_cast_no_check (eq_refl (Some true)). Qed.
