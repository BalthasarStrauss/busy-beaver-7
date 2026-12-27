(* BSIM7_5707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63375402159 ops=36289138 p=6 *)
Lemma bsim_5707_00 : halts (TM_from_str "1RB1RC_1RC0RB_0LD0LG_1LF1LE_0LD0LC_1LA1LD_---0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36289154). vm_cast_no_check (eq_refl (Some true)). Qed.
