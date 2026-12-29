(* BSIM7_15043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3692466980243 ops=22407496 p=12 *)
Lemma bsim_15043_00 : halts (TM_from_str "1RB0RF_1LC1LE_0LD0LB_1RE0LF_1LD0LD_1RG1RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22407512). vm_cast_no_check (eq_refl (Some true)). Qed.
