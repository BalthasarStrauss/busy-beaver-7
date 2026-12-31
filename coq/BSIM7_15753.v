(* BSIM7_15753.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82446590961186 ops=27408770 p=7 *)
Lemma bsim_15753_00 : halts (TM_from_str "1RB1RE_1LC0LA_1RA1LD_0LB0RG_1RF1RD_1LG0RE_---0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27408786). vm_cast_no_check (eq_refl (Some true)). Qed.
