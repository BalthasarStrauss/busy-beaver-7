(* BSIM7_5396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37963956090671 ops=26427764 p=12 *)
Lemma bsim_5396_00 : halts (TM_from_str "1RB0RF_0RC0RE_1LD1RD_0LE---_0LF1RA_1RG0LG_0RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26427780). vm_cast_no_check (eq_refl (Some true)). Qed.
