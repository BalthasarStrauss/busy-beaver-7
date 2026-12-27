(* BSIM7_10237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104241959561707 ops=43882421 p=12 *)
Lemma bsim_10237_00 : halts (TM_from_str "1RB1LF_1LC1LE_0LF1LD_1LA---_1RG1LC_1LE0RA_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43882437). vm_cast_no_check (eq_refl (Some true)). Qed.
