(* BSIM7_1767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=920852154170 ops=5114932 p=12 *)
Lemma bsim_1767_00 : halts (TM_from_str "1RB1LA_1RC0RG_0RD0LC_1LE1RF_1LC---_1RD0LG_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 5114948). vm_cast_no_check (eq_refl (Some true)). Qed.
