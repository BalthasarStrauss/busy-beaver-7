(* BSIM7_3056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84442789411275 ops=36130850 p=12 *)
Lemma bsim_3056_00 : halts (TM_from_str "1RB1LB_1LB1LC_1LD0RC_1RE1RF_0LA1RC_---1LG_0LE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36130866). vm_cast_no_check (eq_refl (Some true)). Qed.
