(* BSIM7_8835.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8835) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101157427153754 ops=40748620 p=12 *)
Lemma bsim_8835_00 : halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF0LE_1RG1RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40748636). vm_cast_no_check (eq_refl (Some true)). Qed.
