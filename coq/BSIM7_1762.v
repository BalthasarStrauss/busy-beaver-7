(* BSIM7_1762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41024248495272 ops=25970063 p=12 *)
Lemma bsim_1762_00 : halts (TM_from_str "1RB1RC_0RC1RG_1LD0RA_0LE0LD_0RA0RF_0LC---_1LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25970079). vm_cast_no_check (eq_refl (Some true)). Qed.
