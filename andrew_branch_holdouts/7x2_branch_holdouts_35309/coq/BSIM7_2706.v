(* BSIM7_2706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20993962773 ops=20961969 p=8 *)
Lemma bsim_2706_00 : halts (TM_from_str "1RB1LE_0RC---_1RD0RC_0LA0RC_0LF0RF_1LD0LG_1LF0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20961985). vm_cast_no_check (eq_refl (Some true)). Qed.
