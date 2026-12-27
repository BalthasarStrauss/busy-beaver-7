(* BSIM7_7904.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73696804223053 ops=33605835 p=12 *)
Lemma bsim_7904_00 : halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_0RE0LF_0LB---_0LB0RE_0RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605851). vm_cast_no_check (eq_refl (Some true)). Qed.
