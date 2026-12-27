(* BSIM7_2357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34473583749 ops=32772341 p=12 *)
Lemma bsim_2357_00 : halts (TM_from_str "1RB1RC_1LC0RD_0LD0LC_1RE0RB_1RF0RG_0LA0RA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32772357). vm_cast_no_check (eq_refl (Some true)). Qed.
