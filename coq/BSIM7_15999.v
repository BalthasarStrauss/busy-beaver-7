(* BSIM7_15999.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15999) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47058105179108 ops=24165600 p=8 *)
Lemma bsim_15999_00 : halts (TM_from_str "1RB---_1RC1RG_0RD1LD_1LE0RC_0LF0LE_1RA1LE_1RF1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24165616). vm_cast_no_check (eq_refl (Some true)). Qed.
