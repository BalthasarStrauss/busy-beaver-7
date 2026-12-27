(* BSIM7_4267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43357406250236 ops=20977013 p=12 *)
Lemma bsim_4267_00 : halts (TM_from_str "1RB0RA_1RC1RA_1RD---_1LE0LE_1LA0LF_0RG1LG_1LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20977029). vm_cast_no_check (eq_refl (Some true)). Qed.
