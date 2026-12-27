(* BSIM7_10657.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10657) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67537786339787 ops=36252458 p=7 *)
Lemma bsim_10657_00 : halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE1LF_1LA1LG_1LD0LD_1LA0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 36252474). vm_cast_no_check (eq_refl (Some true)). Qed.
