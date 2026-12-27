(* BSIM7_6861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46405717577103 ops=28612276 p=8 *)
Lemma bsim_6861_00 : halts (TM_from_str "1RB---_0RC0RD_0LD1RG_0RE1LE_1LF1RC_1LB0LF_1RA1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28612292). vm_cast_no_check (eq_refl (Some true)). Qed.
