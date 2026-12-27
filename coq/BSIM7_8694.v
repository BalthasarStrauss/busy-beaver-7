(* BSIM7_8694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=379269385313 ops=40370739 p=4 *)
Lemma bsim_8694_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LF0LD_0RE0LE_0LC---_0LG0LB_1LA1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 40370755). vm_cast_no_check (eq_refl (Some true)). Qed.
