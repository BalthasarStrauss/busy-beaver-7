(* BSIM7_8238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138646742395545 ops=38543860 p=12 *)
Lemma bsim_8238_00 : halts (TM_from_str "1RB1LE_0RC1RA_0LD0RG_0LE---_0LF1LA_0LA1LC_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38543876). vm_cast_no_check (eq_refl (Some true)). Qed.
