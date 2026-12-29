(* BSIM7_15525.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69211348850 ops=26695312 p=12 *)
Lemma bsim_15525_00 : halts (TM_from_str "1RB1RE_0LC1RG_1LF0LD_1LE1RC_0RA1LD_---0LA_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26695328). vm_cast_no_check (eq_refl (Some true)). Qed.
