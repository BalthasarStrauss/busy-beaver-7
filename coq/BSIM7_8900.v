(* BSIM7_8900.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8900) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39383448017772 ops=40972917 p=12 *)
Lemma bsim_8900_00 : halts (TM_from_str "1RB0RD_0RC0RB_1RD1RA_1LA1LE_0LD0LF_1LD1LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40972933). vm_cast_no_check (eq_refl (Some true)). Qed.
