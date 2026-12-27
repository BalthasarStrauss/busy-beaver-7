(* BSIM7_8434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67785835814398 ops=39749797 p=12 *)
Lemma bsim_8434_00 : halts (TM_from_str "1RB0RG_0RC---_0RD0LF_1RE1RF_1LC1RA_0LE1RE_1LG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39749813). vm_cast_no_check (eq_refl (Some true)). Qed.
