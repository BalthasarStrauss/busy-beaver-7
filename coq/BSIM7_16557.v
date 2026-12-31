(* BSIM7_16557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=857668931375 ops=21054524 p=12 *)
Lemma bsim_16557_00 : halts (TM_from_str "1RB0RF_0LC0LG_1LE1LD_1LC---_1LF1LF_1RG0LC_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21054540). vm_cast_no_check (eq_refl (Some true)). Qed.
