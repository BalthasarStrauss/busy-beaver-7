(* BSIM7_18695.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42421179535256 ops=24257485 p=12 *)
Lemma bsim_18695_00 : halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1LE0LD_1RF0LC_0RA1RF_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24257501). vm_cast_no_check (eq_refl (Some true)). Qed.
