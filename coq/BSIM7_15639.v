(* BSIM7_15639.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20758434528817 ops=26969562 p=12 *)
Lemma bsim_15639_00 : halts (TM_from_str "1RB1RG_0LC1LE_1LA1LD_1LE---_1LB0LF_1RG1RB_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26969578). vm_cast_no_check (eq_refl (Some true)). Qed.
