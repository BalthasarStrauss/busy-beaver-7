(* BSIM7_2267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71788074914682 ops=31728743 p=12 *)
Lemma bsim_2267_00 : halts (TM_from_str "1RB0LD_1LC0LG_1RD1LB_0LF1RE_0RD0RE_1LB---_0LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31728759). vm_cast_no_check (eq_refl (Some true)). Qed.
