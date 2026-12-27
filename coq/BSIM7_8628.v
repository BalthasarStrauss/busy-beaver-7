(* BSIM7_8628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26653353331 ops=34391810 p=8 *)
Lemma bsim_8628_00 : halts (TM_from_str "1RB0LE_0RC0RE_0LD---_1LE0RG_1RF0LD_0RA1RD_1LD0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34391826). vm_cast_no_check (eq_refl (Some true)). Qed.
