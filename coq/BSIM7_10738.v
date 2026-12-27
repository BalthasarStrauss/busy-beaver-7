(* BSIM7_10738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77031152679 ops=45033805 p=8 *)
Lemma bsim_10738_00 : halts (TM_from_str "1RB0RA_1RC1LD_1RD0RF_1RE1RA_1RF0LE_1LG1RA_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45033821). vm_cast_no_check (eq_refl (Some true)). Qed.
