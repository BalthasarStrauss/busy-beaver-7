(* BSIM7_2703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44664411005466 ops=24822889 p=12 *)
Lemma bsim_2703_00 : halts (TM_from_str "1RB1LC_1LA0RG_1LD1LF_0RE1LE_0LE1RC_---1LB_1LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24822905). vm_cast_no_check (eq_refl (Some true)). Qed.
