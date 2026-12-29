(* BSIM7_12459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38026410846235 ops=24311466 p=12 *)
Lemma bsim_12459_00 : halts (TM_from_str "1RB0RG_1RC0LE_0RD0RF_1LA---_0LA1LE_1RA1LB_0LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24311482). vm_cast_no_check (eq_refl (Some true)). Qed.
