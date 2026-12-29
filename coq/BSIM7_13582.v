(* BSIM7_13582.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39295719440 ops=20773452 p=12 *)
Lemma bsim_13582_00 : halts (TM_from_str "1RB1LE_1LC1RG_0RD1LB_1RE1RD_1LF0RB_---0LB_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20773468). vm_cast_no_check (eq_refl (Some true)). Qed.
