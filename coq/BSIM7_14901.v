(* BSIM7_14901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70132986182 ops=26120119 p=12 *)
Lemma bsim_14901_00 : halts (TM_from_str "1RB1LG_1RC0RD_1LD1RA_1RE1LD_---0RF_1LA0LG_1RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26120135). vm_cast_no_check (eq_refl (Some true)). Qed.
