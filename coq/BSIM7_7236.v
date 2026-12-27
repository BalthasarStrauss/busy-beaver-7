(* BSIM7_7236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3570743354765 ops=22862998 p=12 *)
Lemma bsim_7236_00 : halts (TM_from_str "1RB1LG_0RC1RB_0LD0RB_1LE---_0LF1LE_1LA1LC_0LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22863014). vm_cast_no_check (eq_refl (Some true)). Qed.
