(* BSIM7_12357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73696812811301 ops=33605828 p=12 *)
Lemma bsim_12357_00 : halts (TM_from_str "1RB0LE_0RC1RA_1LD0RE_0LE---_1RA0LF_0RG0LG_1LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605844). vm_cast_no_check (eq_refl (Some true)). Qed.
