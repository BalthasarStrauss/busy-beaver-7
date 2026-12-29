(* BSIM7_7594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069889412055515 ops=396015794 p=12 *)
Lemma bsim_7594_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_0LD1RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 396015810). vm_cast_no_check (eq_refl (Some true)). Qed.
