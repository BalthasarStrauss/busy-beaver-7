(* BSIM7_7512.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17257055875562 ops=367885716 p=12 *)
Lemma bsim_7512_00 : halts (TM_from_str "1RB0RD_1LC0RF_1RA0LB_1RE1RG_0RC0RE_1LB0RG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 367885732). vm_cast_no_check (eq_refl (Some true)). Qed.
