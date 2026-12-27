(* BSIM7_6735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24741754736125 ops=29901502 p=12 *)
Lemma bsim_6735_00 : halts (TM_from_str "1RB0LE_0RC0LC_0LD1RA_1LE---_1LG1LF_1LE0LE_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29901518). vm_cast_no_check (eq_refl (Some true)). Qed.
