(* BSIM7_17104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38928843760 ops=23653527 p=12 *)
Lemma bsim_17104_00 : halts (TM_from_str "1RB1RD_0LC1RD_1RA1LD_1RE1LF_0LC0RB_1LG0LA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23653543). vm_cast_no_check (eq_refl (Some true)). Qed.
