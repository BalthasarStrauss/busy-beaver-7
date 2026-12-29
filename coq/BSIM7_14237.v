(* BSIM7_14237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43872222158786 ops=21572890 p=12 *)
Lemma bsim_14237_00 : halts (TM_from_str "1RB0LB_1LC1LF_1LD1LC_1RE0LC_1RG0RF_1RA1RE_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21572906). vm_cast_no_check (eq_refl (Some true)). Qed.
