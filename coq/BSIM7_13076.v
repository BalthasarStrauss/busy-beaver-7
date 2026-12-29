(* BSIM7_13076.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13076) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171261898797611 ops=34773187 p=12 *)
Lemma bsim_13076_00 : halts (TM_from_str "1RB1LA_1RC0LF_0RD0RF_1LE1RA_0LE0LB_1RG0LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34773203). vm_cast_no_check (eq_refl (Some true)). Qed.
