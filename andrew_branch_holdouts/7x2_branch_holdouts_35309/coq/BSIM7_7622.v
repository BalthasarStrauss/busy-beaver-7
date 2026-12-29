(* BSIM7_7622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055912709500861 ops=417864942 p=12 *)
Lemma bsim_7622_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LG_---0RE_0LF1LC_1LG1LE_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 417864958). vm_cast_no_check (eq_refl (Some true)). Qed.
