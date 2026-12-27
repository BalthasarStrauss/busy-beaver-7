(* BSIM7_3060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101341863661249 ops=36608703 p=12 *)
Lemma bsim_3060_00 : halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_---0LA_1RF1RE_0RA1RG_0RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36608719). vm_cast_no_check (eq_refl (Some true)). Qed.
