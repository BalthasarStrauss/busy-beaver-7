(* BSIM7_3385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583137150232 ops=30306845 p=12 *)
Lemma bsim_3385_00 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_1LE0RA_1LD1RE_0LA0LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30306861). vm_cast_no_check (eq_refl (Some true)). Qed.
