(* BSIM7_4755.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42669553648708 ops=21017165 p=12 *)
Lemma bsim_4755_00 : halts (TM_from_str "1RB---_0RC1RA_1RD0LG_1RE1LC_0RF0RA_1LG0LF_0RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21017181). vm_cast_no_check (eq_refl (Some true)). Qed.
