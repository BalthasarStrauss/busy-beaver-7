(* BSIM7_15550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210570115419 ops=21557517 p=8 *)
Lemma bsim_15550_00 : halts (TM_from_str "1RB0LE_0RC---_0RD1RC_1LD0LA_1LG1LF_0LE1LE_1LB0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21557533). vm_cast_no_check (eq_refl (Some true)). Qed.
