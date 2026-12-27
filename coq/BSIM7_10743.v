(* BSIM7_10743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78186080872521 ops=45048766 p=12 *)
Lemma bsim_10743_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0RB_0LA0LE_1LA1RC_0LE0LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45048782). vm_cast_no_check (eq_refl (Some true)). Qed.
