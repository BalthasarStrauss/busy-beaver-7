(* BSIM7_17866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49178270721 ops=25022299 p=6 *)
Lemma bsim_17866_00 : halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_1LB1RE_0RF0RA_0LA0RG_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25022315). vm_cast_no_check (eq_refl (Some true)). Qed.
