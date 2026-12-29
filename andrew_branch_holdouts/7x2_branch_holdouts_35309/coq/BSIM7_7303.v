(* BSIM7_7303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27799366672485 ops=272086280 p=12 *)
Lemma bsim_7303_00 : halts (TM_from_str "1RB0RD_1LC0RF_1RA0LB_1RE1RG_0RC0RE_1LB0LD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 272086296). vm_cast_no_check (eq_refl (Some true)). Qed.
