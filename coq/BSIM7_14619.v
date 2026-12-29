(* BSIM7_14619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26857415182626 ops=25490151 p=12 *)
Lemma bsim_14619_00 : halts (TM_from_str "1RB0RD_0LC1RE_---1LD_1RB1LE_0LF1RA_0RC1LG_0LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25490167). vm_cast_no_check (eq_refl (Some true)). Qed.
