(* BSIM7_15345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14272136259582 ops=25999508 p=12 *)
Lemma bsim_15345_00 : halts (TM_from_str "1RB1RG_1RC0LA_1LD1LA_---1RE_1LF1LE_0LG0LC_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25999524). vm_cast_no_check (eq_refl (Some true)). Qed.
