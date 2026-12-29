(* BSIM7_6568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1217776487382698 ops=120730986 p=12 *)
Lemma bsim_6568_00 : halts (TM_from_str "1RB1RE_1RC1LG_1LD0RG_0LE0LD_1RF1RB_0RA---_0LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 120731002). vm_cast_no_check (eq_refl (Some true)). Qed.
