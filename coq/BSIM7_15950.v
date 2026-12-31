(* BSIM7_15950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62683261609224 ops=20123279 p=12 *)
Lemma bsim_15950_00 : halts (TM_from_str "1RB0RG_1RC0LB_1LD0RE_---1LB_1RG1LF_1RA1RD_0RF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20123295). vm_cast_no_check (eq_refl (Some true)). Qed.
