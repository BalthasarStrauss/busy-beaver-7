(* BSIM7_318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210539466589 ops=72407448 p=12 *)
Lemma bsim_318_00 : halts (TM_from_str "1RB1LC_0LA0RD_1LA0RE_1RC1LE_1RF1RC_1LG1RB_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72407464). vm_cast_no_check (eq_refl (Some true)). Qed.
