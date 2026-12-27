(* BSIM7_4002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31402104234892 ops=34102456 p=12 *)
Lemma bsim_4002_00 : halts (TM_from_str "1RB1LE_0RC1RB_1RD0RG_1RE1LB_0LF0LE_1RA1LA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34102472). vm_cast_no_check (eq_refl (Some true)). Qed.
