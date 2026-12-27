(* BSIM7_10335.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175230098285 ops=44045865 p=12 *)
Lemma bsim_10335_00 : halts (TM_from_str "1RB0RE_1LC0LF_1RD1LD_1RA1RG_1LB1RE_0RD0LA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44045881). vm_cast_no_check (eq_refl (Some true)). Qed.
