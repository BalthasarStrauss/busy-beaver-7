(* BSIM7_18549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42599334364 ops=23478944 p=12 *)
Lemma bsim_18549_00 : halts (TM_from_str "1RB1LF_1RC1RB_1LD1RF_1LG1LE_---1LA_1RD0RC_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23478960). vm_cast_no_check (eq_refl (Some true)). Qed.
