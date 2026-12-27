(* BSIM7_7766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3905901100960 ops=30104503 p=6 *)
Lemma bsim_7766_00 : halts (TM_from_str "1RB1RA_1LC0LG_1LE1LD_0RE1LC_1LF0LB_1RA---_0LD0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30104519). vm_cast_no_check (eq_refl (Some true)). Qed.
