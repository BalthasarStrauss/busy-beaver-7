(* BSIM7_7652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88046103821559 ops=27008728 p=12 *)
Lemma bsim_7652_00 : halts (TM_from_str "1RB0LE_1RC1RD_1LD0RF_0RG1LA_1RC1LE_0LA0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27008744). vm_cast_no_check (eq_refl (Some true)). Qed.
