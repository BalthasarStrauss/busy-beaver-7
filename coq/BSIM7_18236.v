(* BSIM7_18236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39188460439 ops=22286369 p=12 *)
Lemma bsim_18236_00 : halts (TM_from_str "1RB1RG_1LC1RD_1LD1LC_1RE0LF_---0RF_1RA1LA_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22286385). vm_cast_no_check (eq_refl (Some true)). Qed.
