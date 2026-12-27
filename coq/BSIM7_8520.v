(* BSIM7_8520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4792549842619 ops=20499523 p=12 *)
Lemma bsim_8520_00 : halts (TM_from_str "1RB1LC_1LA0RE_1LD0LB_1LA1LC_1RB0RF_0LD1RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20499539). vm_cast_no_check (eq_refl (Some true)). Qed.
