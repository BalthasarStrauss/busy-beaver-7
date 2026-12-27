(* BSIM7_11231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=212325617403282 ops=46634120 p=4 *)
Lemma bsim_11231_00 : halts (TM_from_str "1RB0LB_0RC0RF_1LD---_0LE1RG_0LG1LA_1RG0RB_1RD1LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 46634136). vm_cast_no_check (eq_refl (Some true)). Qed.
