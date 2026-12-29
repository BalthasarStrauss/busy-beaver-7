(* BSIM7_14935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186788394 ops=21075990 p=12 *)
Lemma bsim_14935_00 : halts (TM_from_str "1RB1LA_0RC1RG_1LC1LD_1RE1RF_1RF0RC_---0LA_1RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
