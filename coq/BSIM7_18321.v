(* BSIM7_18321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21150742155990 ops=22743388 p=12 *)
Lemma bsim_18321_00 : halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_1LB0LA_---0RA_0RE1LE_1LG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22743404). vm_cast_no_check (eq_refl (Some true)). Qed.
