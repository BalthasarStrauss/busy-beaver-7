(* BSIM7_3772.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18581820814580 ops=20197377 p=10 *)
Lemma bsim_3772_00 : halts (TM_from_str "1RB0RF_0RC0RG_1RD0LF_1LE1RF_0LF0LE_1RA1RD_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20197393). vm_cast_no_check (eq_refl (Some true)). Qed.
