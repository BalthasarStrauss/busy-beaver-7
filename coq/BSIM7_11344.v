(* BSIM7_11344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1891676655406 ops=46970622 p=5 *)
Lemma bsim_11344_00 : halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_1RC1RB_1RF1LA_---1RG_0RD0RG") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 46970638). vm_cast_no_check (eq_refl (Some true)). Qed.
