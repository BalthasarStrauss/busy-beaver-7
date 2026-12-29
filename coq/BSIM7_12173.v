(* BSIM7_12173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7284965897312 ops=31976432 p=12 *)
Lemma bsim_12173_00 : halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA0LE_1LC0LD_0LA1RC_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31976448). vm_cast_no_check (eq_refl (Some true)). Qed.
