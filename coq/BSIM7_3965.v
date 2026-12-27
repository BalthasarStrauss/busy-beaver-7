(* BSIM7_3965.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22018658974657 ops=28998636 p=12 *)
Lemma bsim_3965_00 : halts (TM_from_str "1RB---_0RC0RA_1LD0LC_1RE0LC_1RF0RE_1LD1RG_0RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28998652). vm_cast_no_check (eq_refl (Some true)). Qed.
