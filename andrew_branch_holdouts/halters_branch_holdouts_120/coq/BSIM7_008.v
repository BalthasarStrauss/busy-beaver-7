(* BSIM7_008.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1041332185 ops=4074555 p=10 *)
Lemma bsim_008_00 : halts (TM_from_str "1RB1RG_1RC1RA_0RD1RB_1LE0RC_1LF---_1RE1LA_1RA0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 4074571). vm_cast_no_check (eq_refl (Some true)). Qed.
