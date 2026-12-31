(* BSIM7_16854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32700214609197 ops=23180768 p=12 *)
Lemma bsim_16854_00 : halts (TM_from_str "1RB0LF_1RC0LA_1RD0RA_1RE0RG_1LB0RD_1LB0LA_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23180784). vm_cast_no_check (eq_refl (Some true)). Qed.
