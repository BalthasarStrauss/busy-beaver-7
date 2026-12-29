(* BSIM7_11912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99447448320 ops=34493086 p=12 *)
Lemma bsim_11912_00 : halts (TM_from_str "1RB0LE_0LB0RC_0LD0RF_1LE1LC_1RB1LD_---1RG_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34493102). vm_cast_no_check (eq_refl (Some true)). Qed.
