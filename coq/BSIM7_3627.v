(* BSIM7_3627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57599641268218 ops=39843857 p=12 *)
Lemma bsim_3627_00 : halts (TM_from_str "1RB0RE_1LC1LD_1RA0LD_0LB0LD_1RF1LG_0RC1RE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39843873). vm_cast_no_check (eq_refl (Some true)). Qed.
