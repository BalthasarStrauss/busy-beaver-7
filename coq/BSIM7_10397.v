(* BSIM7_10397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54998660207004 ops=44385900 p=12 *)
Lemma bsim_10397_00 : halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_1RA0LC_1RF0RD_0RG---_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44385916). vm_cast_no_check (eq_refl (Some true)). Qed.
