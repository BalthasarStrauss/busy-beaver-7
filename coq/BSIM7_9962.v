(* BSIM7_9962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47547791323 ops=43523444 p=12 *)
Lemma bsim_9962_00 : halts (TM_from_str "1RB0RD_1RC0RB_1LD1LE_1LA0LC_1LF1RA_0LG---_0RC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43523460). vm_cast_no_check (eq_refl (Some true)). Qed.
