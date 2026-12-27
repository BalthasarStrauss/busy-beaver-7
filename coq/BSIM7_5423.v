(* BSIM7_5423.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50557924984552 ops=29620065 p=12 *)
Lemma bsim_5423_00 : halts (TM_from_str "1RB0RE_0RC1RF_1LD0RA_0LE0LD_0LF0LE_1RG1LD_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29620081). vm_cast_no_check (eq_refl (Some true)). Qed.
