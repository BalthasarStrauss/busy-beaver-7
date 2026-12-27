(* BSIM7_1850.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35561599014141 ops=26950513 p=12 *)
Lemma bsim_1850_00 : halts (TM_from_str "1RB1LF_0LC1LF_0RE0LD_1LB---_1LA1RG_1LD1LC_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26950529). vm_cast_no_check (eq_refl (Some true)). Qed.
