(* BSIM7_1950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50772259012537 ops=28176517 p=12 *)
Lemma bsim_1950_00 : halts (TM_from_str "1RB1RF_1LC---_0LC1LD_0RE0LD_1LF1RA_1RG0RD_1LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28176533). vm_cast_no_check (eq_refl (Some true)). Qed.
