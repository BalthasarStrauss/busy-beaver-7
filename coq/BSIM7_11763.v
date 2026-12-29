(* BSIM7_11763.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11763) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117770453509323 ops=20114325 p=12 *)
Lemma bsim_11763_00 : halts (TM_from_str "1RB0LA_0RC---_1RD0LG_1LE1RE_1RC1LF_0LA0LE_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20114341). vm_cast_no_check (eq_refl (Some true)). Qed.
