(* BSIM7_2771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92826399601007 ops=33474308 p=7 *)
Lemma bsim_2771_00 : halts (TM_from_str "1RB0LC_0LC0LG_1RE1LD_1LB0RE_1RF1LF_0RD1RD_---0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33474324). vm_cast_no_check (eq_refl (Some true)). Qed.
