(* BSIM7_3784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42660201842 ops=21807338 p=12 *)
Lemma bsim_3784_00 : halts (TM_from_str "1RB0RC_1LB1RA_1LD1RC_0LA1LE_1LD0LF_1LG0LA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21807354). vm_cast_no_check (eq_refl (Some true)). Qed.
