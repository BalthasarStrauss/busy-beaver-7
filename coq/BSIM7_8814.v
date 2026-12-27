(* BSIM7_8814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=232872940564574 ops=40677981 p=12 *)
Lemma bsim_8814_00 : halts (TM_from_str "1RB1LD_1RC1RE_1LA0RA_1RC0LD_0RC1RF_0RA1RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40677997). vm_cast_no_check (eq_refl (Some true)). Qed.
