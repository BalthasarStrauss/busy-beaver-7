(* BSIM7_3219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26062524252659 ops=25242699 p=12 *)
Lemma bsim_3219_00 : halts (TM_from_str "1RB---_1LC1RG_0LD0LC_0RE1LC_1RF0RA_0RB1RE_0LF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25242715). vm_cast_no_check (eq_refl (Some true)). Qed.
