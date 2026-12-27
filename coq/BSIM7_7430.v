(* BSIM7_7430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165149585953765 ops=21849716 p=12 *)
Lemma bsim_7430_00 : halts (TM_from_str "1RB1LD_0RC---_1RD1RG_0LE0RF_0LA1LE_0RA1RC_1RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21849732). vm_cast_no_check (eq_refl (Some true)). Qed.
