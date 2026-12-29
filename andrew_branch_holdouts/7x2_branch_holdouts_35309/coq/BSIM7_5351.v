(* BSIM7_5351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140658840 ops=87855103 p=10 *)
Lemma bsim_5351_00 : halts (TM_from_str "1RB1RE_1LC1RB_0LF1LD_1RB1RA_0RC0RB_---0LG_1RE1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855119). vm_cast_no_check (eq_refl (Some true)). Qed.
