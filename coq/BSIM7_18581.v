(* BSIM7_18581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38928843761 ops=23653527 p=12 *)
Lemma bsim_18581_00 : halts (TM_from_str "1RB1LF_0LC0RD_1RE1LA_0LC1RA_1RD---_1LC0LG_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23653543). vm_cast_no_check (eq_refl (Some true)). Qed.
