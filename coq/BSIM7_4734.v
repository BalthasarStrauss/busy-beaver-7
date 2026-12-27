(* BSIM7_4734.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36544880447730 ops=34907617 p=12 *)
Lemma bsim_4734_00 : halts (TM_from_str "1RB1RA_1RC1RG_1LD0RC_1LF0LE_0LD1LD_1RA1RC_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34907633). vm_cast_no_check (eq_refl (Some true)). Qed.
