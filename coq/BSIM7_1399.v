(* BSIM7_1399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17431559893609 ops=20256964 p=12 *)
Lemma bsim_1399_00 : halts (TM_from_str "1RB1RF_1RC---_1RD0LE_1LE0LF_0RC0RA_1LD1LG_0LD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20256980). vm_cast_no_check (eq_refl (Some true)). Qed.
