(* BSIM7_14391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67797418785 ops=25070970 p=12 *)
Lemma bsim_14391_00 : halts (TM_from_str "1RB0RB_1LC1LD_0LE1LD_0LB0RF_1LF0LA_1RG1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25070986). vm_cast_no_check (eq_refl (Some true)). Qed.
