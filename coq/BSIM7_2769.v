(* BSIM7_2769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122722270386262 ops=32850542 p=12 *)
Lemma bsim_2769_00 : halts (TM_from_str "1RB0RF_1LC1RC_1RG0LD_1LE0LD_1RA0LC_1RD---_0RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32850558). vm_cast_no_check (eq_refl (Some true)). Qed.
