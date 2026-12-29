(* BSIM7_7558.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7558) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069888797546934 ops=385773980 p=12 *)
Lemma bsim_7558_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RC1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385773996). vm_cast_no_check (eq_refl (Some true)). Qed.
