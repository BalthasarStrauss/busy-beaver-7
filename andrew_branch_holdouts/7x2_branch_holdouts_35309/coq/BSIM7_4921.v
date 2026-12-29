(* BSIM7_4921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=461577927307520 ops=68567794 p=12 *)
Lemma bsim_4921_00 : halts (TM_from_str "1RB1RF_1RC0RA_1RD0LG_1LE0LB_1LA0LE_1RG1RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68567810). vm_cast_no_check (eq_refl (Some true)). Qed.
