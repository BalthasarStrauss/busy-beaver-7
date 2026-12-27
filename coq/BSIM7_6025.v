(* BSIM7_6025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176921175376097 ops=37046485 p=12 *)
Lemma bsim_6025_00 : halts (TM_from_str "1RB0LF_0RC0LE_1RD1RE_1RE1RA_1LF1RF_0RG1LB_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37046501). vm_cast_no_check (eq_refl (Some true)). Qed.
