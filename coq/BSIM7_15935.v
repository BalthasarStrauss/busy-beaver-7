(* BSIM7_15935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19231336605 ops=27761401 p=4 *)
Lemma bsim_15935_00 : halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1LE0LG_1RC0LD_0RE0RA_0RA0LC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 27761417). vm_cast_no_check (eq_refl (Some true)). Qed.
