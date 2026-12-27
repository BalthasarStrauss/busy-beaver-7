(* BSIM7_9391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87331017350 ops=42195296 p=8 *)
Lemma bsim_9391_00 : halts (TM_from_str "1RB0LE_1LC0LC_1LD0LC_1RE0LA_1RA0RF_1RE1RG_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42195312). vm_cast_no_check (eq_refl (Some true)). Qed.
