(* BSIM7_9633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72221337282 ops=26159250 p=12 *)
Lemma bsim_9633_00 : halts (TM_from_str "1RB0RC_1LC1RA_1LA0LD_1LE1RB_0RF1LA_0RG1RF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26159266). vm_cast_no_check (eq_refl (Some true)). Qed.
