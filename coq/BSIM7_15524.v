(* BSIM7_15524.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15524) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86482253086 ops=26695312 p=12 *)
Lemma bsim_15524_00 : halts (TM_from_str "1RB1RE_0LC1RC_1RG0LD_1LE1RF_0RA1LD_1LD1LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26695328). vm_cast_no_check (eq_refl (Some true)). Qed.
