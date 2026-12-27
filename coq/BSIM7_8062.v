(* BSIM7_8062.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8062) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65128432109 ops=30074142 p=12 *)
Lemma bsim_8062_00 : halts (TM_from_str "1RB0LG_0LC1LE_---1LD_1LE1RA_1LF1LD_0RG1LB_0RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30074158). vm_cast_no_check (eq_refl (Some true)). Qed.
