(* BSIM7_18124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19370080413539 ops=21356924 p=12 *)
Lemma bsim_18124_00 : halts (TM_from_str "1RB1LG_0RC1RF_1RD---_0LE1LD_1LA0LD_1RG0LD_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21356940). vm_cast_no_check (eq_refl (Some true)). Qed.
