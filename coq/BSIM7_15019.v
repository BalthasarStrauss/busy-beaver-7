(* BSIM7_15019.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15019) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18953245784384 ops=20367112 p=12 *)
Lemma bsim_15019_00 : halts (TM_from_str "1RB---_1RC0RD_1LD1RA_0RF1LE_1RB1LF_0LG1RG_1RE0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20367128). vm_cast_no_check (eq_refl (Some true)). Qed.
