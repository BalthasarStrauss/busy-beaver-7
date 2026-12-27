(* BSIM7_10939.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=290220779731 ops=46211256 p=8 *)
Lemma bsim_10939_00 : halts (TM_from_str "1RB0RA_1RC0RD_1LD1LC_1RE0LC_1RF0RA_0RG0RD_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46211272). vm_cast_no_check (eq_refl (Some true)). Qed.
