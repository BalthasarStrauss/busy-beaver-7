(* BSIM7_6358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=217963976915980 ops=36501301 p=8 *)
Lemma bsim_6358_00 : halts (TM_from_str "1RB0RE_1LC1LG_0LD0LC_1RE1LA_0RF0LE_1LC0RD_---0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36501317). vm_cast_no_check (eq_refl (Some true)). Qed.
