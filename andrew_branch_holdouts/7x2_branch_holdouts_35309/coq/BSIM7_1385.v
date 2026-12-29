(* BSIM7_1385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367656753437 ops=2392278 p=12 *)
Lemma bsim_1385_00 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_1LA0RG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2392294). vm_cast_no_check (eq_refl (Some true)). Qed.
