(* BSIM7_17445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19535171707261 ops=24476527 p=12 *)
Lemma bsim_17445_00 : halts (TM_from_str "1RB---_1LC1RD_1LD1RD_0RF0RE_0RB1RG_0LG0LF_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24476543). vm_cast_no_check (eq_refl (Some true)). Qed.
