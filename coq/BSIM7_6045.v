(* BSIM7_6045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71842016580951 ops=37228090 p=8 *)
Lemma bsim_6045_00 : halts (TM_from_str "1RB0RD_1LC1RE_0LD1LC_1RA0LB_1RG1RF_0LA1RE_0RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37228106). vm_cast_no_check (eq_refl (Some true)). Qed.
