(* BSIM7_10956.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10956) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=287825725593 ops=46329540 p=12 *)
Lemma bsim_10956_00 : halts (TM_from_str "1RB---_1LC0RF_1LA1LD_0LE0LF_1LF1LB_1RG0RC_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46329556). vm_cast_no_check (eq_refl (Some true)). Qed.
