(* BSIM7_4595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152649158978 ops=30306845 p=12 *)
Lemma bsim_4595_00 : halts (TM_from_str "1RB0RF_0LC1LD_1LG1RD_1RE0RA_1LA0LC_---1RC_0RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30306861). vm_cast_no_check (eq_refl (Some true)). Qed.
