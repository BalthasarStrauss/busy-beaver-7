(* BSIM7_9018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106459040128 ops=41384117 p=8 *)
Lemma bsim_9018_00 : halts (TM_from_str "1RB0LF_1LC0RF_0LD0RD_1LE1LC_1RA0RA_1LD1RG_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41384133). vm_cast_no_check (eq_refl (Some true)). Qed.
