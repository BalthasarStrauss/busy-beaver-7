(* BSIM7_16417.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27925248690492 ops=21716795 p=12 *)
Lemma bsim_16417_00 : halts (TM_from_str "1RB1RG_0RC1RA_1LD1RA_0LE0LC_---1LF_1RD0LF_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21716811). vm_cast_no_check (eq_refl (Some true)). Qed.
