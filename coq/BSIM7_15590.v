(* BSIM7_15590.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22439912695927 ops=26233489 p=12 *)
Lemma bsim_15590_00 : halts (TM_from_str "1RB0LE_1RC0LB_1RD---_0RE1RG_1LF1RD_1LA0LF_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26233505). vm_cast_no_check (eq_refl (Some true)). Qed.
