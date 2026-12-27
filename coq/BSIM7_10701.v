(* BSIM7_10701.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146290627717774 ops=44842470 p=12 *)
Lemma bsim_10701_00 : halts (TM_from_str "1RB1LF_0RC0RD_1LD1RG_0LE0LD_1RF1LD_1RB0RF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44842486). vm_cast_no_check (eq_refl (Some true)). Qed.
