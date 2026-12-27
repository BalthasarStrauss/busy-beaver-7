(* BSIM7_4341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47019111051871 ops=30254019 p=12 *)
Lemma bsim_4341_00 : halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_0LE0LC_0RA0RG_0LG1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254035). vm_cast_no_check (eq_refl (Some true)). Qed.
