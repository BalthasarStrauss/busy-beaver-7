(* BSIM7_16404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51879045642308 ops=21665805 p=12 *)
Lemma bsim_16404_00 : halts (TM_from_str "1RB0RF_0RC0LE_1LD1RG_1LE1LC_0RF0LD_---1RA_0LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21665821). vm_cast_no_check (eq_refl (Some true)). Qed.
