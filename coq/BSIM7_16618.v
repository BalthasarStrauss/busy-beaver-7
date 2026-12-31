(* BSIM7_16618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86512595822 ops=22478878 p=12 *)
Lemma bsim_16618_00 : halts (TM_from_str "1RB0RF_1LC1RD_0RA1LD_0LE1LF_1RC1LD_1RG0LE_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478894). vm_cast_no_check (eq_refl (Some true)). Qed.
