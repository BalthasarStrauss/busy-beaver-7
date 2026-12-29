(* BSIM7_14444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15948025046409 ops=23107578 p=7 *)
Lemma bsim_14444_00 : halts (TM_from_str "1RB0RE_1LC0RF_0RG1LD_1RA0LD_---0LD_0RB1RC_1RD1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23107594). vm_cast_no_check (eq_refl (Some true)). Qed.
