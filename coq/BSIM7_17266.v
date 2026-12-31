(* BSIM7_17266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47058105179182 ops=24165600 p=8 *)
Lemma bsim_17266_00 : halts (TM_from_str "1RB---_1RC1RG_0RD1LD_1LE0RC_0LF0LE_1RA1LE_1RF0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24165616). vm_cast_no_check (eq_refl (Some true)). Qed.
