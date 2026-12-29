(* BSIM7_7561.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069888633677992 ops=385773980 p=12 *)
Lemma bsim_7561_00 : halts (TM_from_str "1RB1LA_1LA0LC_1LF1LD_1RE1LB_0RC0RE_0RD1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385773996). vm_cast_no_check (eq_refl (Some true)). Qed.
