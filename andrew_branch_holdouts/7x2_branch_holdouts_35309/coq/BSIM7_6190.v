(* BSIM7_6190.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6190) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=625343339582415 ops=96134057 p=12 *)
Lemma bsim_6190_00 : halts (TM_from_str "1RB1RC_1LA---_1LD0RC_0RA1LE_0LF0LG_0LA0RG_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96134073). vm_cast_no_check (eq_refl (Some true)). Qed.
