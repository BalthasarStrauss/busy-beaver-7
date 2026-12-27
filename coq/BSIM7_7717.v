(* BSIM7_7717.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25000350767624 ops=28866302 p=12 *)
Lemma bsim_7717_00 : halts (TM_from_str "1RB0RC_0LA1RG_1RD0LE_1LE0LF_1LC1LE_---1RA_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28866318). vm_cast_no_check (eq_refl (Some true)). Qed.
