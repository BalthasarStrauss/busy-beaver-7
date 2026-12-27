(* BSIM7_6990.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28673958295610 ops=28543470 p=8 *)
Lemma bsim_6990_00 : halts (TM_from_str "1RB---_1RC0LF_1RD0RF_0RE0LF_1RF1RA_1LG0RC_0LB0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28543486). vm_cast_no_check (eq_refl (Some true)). Qed.
