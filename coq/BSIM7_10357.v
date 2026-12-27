(* BSIM7_10357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124701688984 ops=44135139 p=12 *)
Lemma bsim_10357_00 : halts (TM_from_str "1RB0RC_0RC1RF_1LD0LE_0LE1LD_1RB1LE_0RG0RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44135155). vm_cast_no_check (eq_refl (Some true)). Qed.
