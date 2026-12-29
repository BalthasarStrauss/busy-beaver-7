(* BSIM7_15444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72292599479 ops=26520930 p=12 *)
Lemma bsim_15444_00 : halts (TM_from_str "1RB0LE_1LC0RG_1RF1RD_0LD1LA_1LB0RC_---1RE_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26520946). vm_cast_no_check (eq_refl (Some true)). Qed.
