(* BSIM7_10007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571985734026 ops=43740786 p=12 *)
Lemma bsim_10007_00 : halts (TM_from_str "1RB0RG_1LC0RF_1RG0RD_1RF1LE_0LD0LE_1RA---_1LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
