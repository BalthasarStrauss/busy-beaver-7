(* BSIM7_6749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36991476510305 ops=31777545 p=7 *)
Lemma bsim_6749_00 : halts (TM_from_str "1RB1LC_1LA0LF_1LD0RC_1RE---_0LB1LE_0RC0LG_1RG1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31777561). vm_cast_no_check (eq_refl (Some true)). Qed.
