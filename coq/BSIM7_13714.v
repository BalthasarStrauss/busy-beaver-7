(* BSIM7_13714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24387305676 ops=20170072 p=12 *)
Lemma bsim_13714_00 : halts (TM_from_str "1RB1LF_1LC1RA_1RG1RD_0RE1LD_0RC1LF_0LB0LE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20170088). vm_cast_no_check (eq_refl (Some true)). Qed.
