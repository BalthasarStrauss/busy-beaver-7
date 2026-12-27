(* BSIM7_3663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32700200602048 ops=21992956 p=12 *)
Lemma bsim_3663_00 : halts (TM_from_str "1RB0LF_1RC0RF_1RD0RG_1LE0RC_1LA0LF_1RA0LE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21992972). vm_cast_no_check (eq_refl (Some true)). Qed.
