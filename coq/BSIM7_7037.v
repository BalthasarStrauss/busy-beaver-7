(* BSIM7_7037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7037) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55788799270129 ops=34112755 p=12 *)
Lemma bsim_7037_00 : halts (TM_from_str "1RB1LF_0RC1RF_1LD0RF_1LE0LD_1RC1RE_1RA1LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34112771). vm_cast_no_check (eq_refl (Some true)). Qed.
