(* BSIM7_1636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=538708597652 ops=3790354 p=12 *)
Lemma bsim_1636_00 : halts (TM_from_str "1RB1LA_1RC1RG_1LD0RD_1RG0LE_1LC1LF_0LA---_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3790370). vm_cast_no_check (eq_refl (Some true)). Qed.
