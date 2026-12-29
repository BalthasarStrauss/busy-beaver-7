(* BSIM7_14741.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63429087775649 ops=25885647 p=10 *)
Lemma bsim_14741_00 : halts (TM_from_str "1RB0RA_1RC1LA_1LD0RF_0LE0LD_0LF0LC_1RG1RB_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25885663). vm_cast_no_check (eq_refl (Some true)). Qed.
