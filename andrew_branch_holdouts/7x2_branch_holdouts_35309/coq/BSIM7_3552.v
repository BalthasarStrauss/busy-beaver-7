(* BSIM7_3552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081393687210 ops=31098900 p=12 *)
Lemma bsim_3552_00 : halts (TM_from_str "1RB0LF_1LC0RG_0RE0LD_0RE1LG_1RA0RF_---1LA_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31098916). vm_cast_no_check (eq_refl (Some true)). Qed.
