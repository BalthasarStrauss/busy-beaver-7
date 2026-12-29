(* BSIM7_1877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1182703170194 ops=6988165 p=12 *)
Lemma bsim_1877_00 : halts (TM_from_str "1RB0RF_1LC0RC_1RA1LD_1RB1LE_1LD0LE_1RG0RE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6988181). vm_cast_no_check (eq_refl (Some true)). Qed.
