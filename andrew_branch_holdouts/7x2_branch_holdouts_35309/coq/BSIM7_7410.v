(* BSIM7_7410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27435201648 ops=311610442 p=12 *)
Lemma bsim_7410_00 : halts (TM_from_str "1RB---_0RC1RA_1RD0LF_1RE1RF_1LC1RG_1RB0LE_1RE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 311610458). vm_cast_no_check (eq_refl (Some true)). Qed.
