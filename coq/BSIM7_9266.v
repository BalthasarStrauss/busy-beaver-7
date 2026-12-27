(* BSIM7_9266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78187001865978 ops=41553887 p=12 *)
Lemma bsim_9266_00 : halts (TM_from_str "1RB0RG_1RC0RE_1LD0RF_0LE1LD_1RA0LD_0RD1RB_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41553903). vm_cast_no_check (eq_refl (Some true)). Qed.
