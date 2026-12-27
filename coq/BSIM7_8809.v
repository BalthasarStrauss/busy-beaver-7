(* BSIM7_8809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7180329570661 ops=40640748 p=6 *)
Lemma bsim_8809_00 : halts (TM_from_str "1RB1RC_1LB1LC_0RD0RA_1LE0LD_0RF1LD_---1RG_1RA1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 40640764). vm_cast_no_check (eq_refl (Some true)). Qed.
