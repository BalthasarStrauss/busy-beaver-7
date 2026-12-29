(* BSIM7_11701.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50040361230427 ops=22244972 p=12 *)
Lemma bsim_11701_00 : halts (TM_from_str "1RB1LC_1RC0LA_1RD0LC_0RE0RG_1LF1RA_1LE0RB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22244988). vm_cast_no_check (eq_refl (Some true)). Qed.
