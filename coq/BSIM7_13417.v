(* BSIM7_13417.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26653383631 ops=34391810 p=8 *)
Lemma bsim_13417_00 : halts (TM_from_str "1RB0LD_1RC0RD_1LB---_1RF0LE_1LD0RG_0RA1RE_1LE0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34391826). vm_cast_no_check (eq_refl (Some true)). Qed.
