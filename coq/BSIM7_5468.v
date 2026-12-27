(* BSIM7_5468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1781210759054048 ops=34643474 p=11 *)
Lemma bsim_5468_00 : halts (TM_from_str "1RB0LG_1LC1LB_1RE1LD_1LA1RD_1RF0RE_1RA1LD_---0LF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 34643490). vm_cast_no_check (eq_refl (Some true)). Qed.
