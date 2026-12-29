(* BSIM7_14551.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60917832719675 ops=25312655 p=12 *)
Lemma bsim_14551_00 : halts (TM_from_str "1RB0LA_1RC1RF_0RD1RE_0LE0RB_1LA1RB_1RE0RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25312671). vm_cast_no_check (eq_refl (Some true)). Qed.
