(* BSIM7_18781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27022651674 ops=24879094 p=12 *)
Lemma bsim_18781_00 : halts (TM_from_str "1RB0RC_1RC0RA_1LD1RF_0RG0LE_0LF1LE_1RD1LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24879110). vm_cast_no_check (eq_refl (Some true)). Qed.
