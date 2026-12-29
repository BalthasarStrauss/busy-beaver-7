(* BSIM7_4973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=659396836747025 ops=70420988 p=12 *)
Lemma bsim_4973_00 : halts (TM_from_str "1RB0RC_0LA0RB_1RD0LD_1LC1LE_1LG1LF_1LA0RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70421004). vm_cast_no_check (eq_refl (Some true)). Qed.
