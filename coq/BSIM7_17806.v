(* BSIM7_17806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85548052751325 ops=22152474 p=12 *)
Lemma bsim_17806_00 : halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE1RA_1LF0RE_1LG0RF_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22152490). vm_cast_no_check (eq_refl (Some true)). Qed.
