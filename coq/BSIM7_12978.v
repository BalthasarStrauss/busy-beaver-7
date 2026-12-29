(* BSIM7_12978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8102026876435 ops=23671806 p=12 *)
Lemma bsim_12978_00 : halts (TM_from_str "1RB1LC_1LC0RC_1RF1LD_0LE0RF_1LB1LE_---1RG_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23671822). vm_cast_no_check (eq_refl (Some true)). Qed.
