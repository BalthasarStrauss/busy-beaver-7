(* BSIM7_11998.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11998) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54471785784947 ops=27927180 p=7 *)
Lemma bsim_11998_00 : halts (TM_from_str "1RB1LD_0LB0RC_0RD1RF_1LE0LE_1RC0LE_1LA1RG_---0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27927196). vm_cast_no_check (eq_refl (Some true)). Qed.
