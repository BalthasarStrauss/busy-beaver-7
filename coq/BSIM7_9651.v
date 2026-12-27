(* BSIM7_9651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25000324787040 ops=28866288 p=12 *)
Lemma bsim_9651_00 : halts (TM_from_str "1RB1RA_1LC0RA_1RA1LD_1RD1LE_1LG0RF_1LD0LB_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28866304). vm_cast_no_check (eq_refl (Some true)). Qed.
