(* BSIM7_1555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23212051897 ops=22311134 p=10 *)
Lemma bsim_1555_00 : halts (TM_from_str "1RB1RG_1RC0LD_1RD0LE_0LC0RA_1RB1LF_1LD1LC_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22311150). vm_cast_no_check (eq_refl (Some true)). Qed.
