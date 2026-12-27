(* BSIM7_10872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=247776279908102 ops=45728102 p=12 *)
Lemma bsim_10872_00 : halts (TM_from_str "1RB0LF_0RC0LF_1LD1RA_1LE0LB_1RC0LD_1LG0RE_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45728118). vm_cast_no_check (eq_refl (Some true)). Qed.
