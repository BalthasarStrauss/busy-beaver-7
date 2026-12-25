(* BSIM7_1292.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1292) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39931911621 ops=21211789 p=12 *)
Lemma bsim_1292_00 : halts (TM_from_str "1RB1LC_0LA1RE_0LD0LE_0RE1LF_1RB1RD_1LG1RA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211805). vm_cast_no_check (eq_refl (Some true)). Qed.
