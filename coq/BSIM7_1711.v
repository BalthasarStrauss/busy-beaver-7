(* BSIM7_1711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32112784411118 ops=25339696 p=7 *)
Lemma bsim_1711_00 : halts (TM_from_str "1RB---_1LC1LE_1RD1RC_0LB0RC_1LF0LD_0LG1LE_0LA0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25339712). vm_cast_no_check (eq_refl (Some true)). Qed.
