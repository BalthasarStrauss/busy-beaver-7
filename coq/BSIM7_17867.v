(* BSIM7_17867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49178274417 ops=25022299 p=6 *)
Lemma bsim_17867_00 : halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_1LB1RE_1RF0RA_0LG0RG_---0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25022315). vm_cast_no_check (eq_refl (Some true)). Qed.
