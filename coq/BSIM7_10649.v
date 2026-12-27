(* BSIM7_10649.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10677245370191 ops=34294266 p=10 *)
Lemma bsim_10649_00 : halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1RG1LE_0LC1RA_0RE---_1RG0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34294282). vm_cast_no_check (eq_refl (Some true)). Qed.
