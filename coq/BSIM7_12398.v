(* BSIM7_12398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=289216877167 ops=39086454 p=12 *)
Lemma bsim_12398_00 : halts (TM_from_str "1RB1LC_1RC0RF_0LD0LG_0LF1LE_1LA0LB_0RA1RF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39086470). vm_cast_no_check (eq_refl (Some true)). Qed.
