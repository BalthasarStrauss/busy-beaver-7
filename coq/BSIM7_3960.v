(* BSIM7_3960.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3960) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5597346485781 ops=27646869 p=8 *)
Lemma bsim_3960_00 : halts (TM_from_str "1RB0RA_1RC0LB_1LD0RE_0LA0LC_1RF0RG_0LB0RB_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27646885). vm_cast_no_check (eq_refl (Some true)). Qed.
