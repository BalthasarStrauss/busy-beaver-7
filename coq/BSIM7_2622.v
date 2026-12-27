(* BSIM7_2622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=347280043349576 ops=30898639 p=10 *)
Lemma bsim_2622_00 : halts (TM_from_str "1RB0RC_1LC0RF_1RG0LD_0LE0LC_1LA1RA_1LG1RB_0RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30898655). vm_cast_no_check (eq_refl (Some true)). Qed.
