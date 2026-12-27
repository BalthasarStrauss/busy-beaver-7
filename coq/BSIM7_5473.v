(* BSIM7_5473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178857192248361 ops=34747329 p=12 *)
Lemma bsim_5473_00 : halts (TM_from_str "1RB0RG_1LC1RA_---0RD_1RA1LE_0LD0RF_0RB0LD_0LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34747345). vm_cast_no_check (eq_refl (Some true)). Qed.
