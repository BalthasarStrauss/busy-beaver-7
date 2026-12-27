(* BSIM7_2446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34226416354 ops=33830235 p=10 *)
Lemma bsim_2446_00 : halts (TM_from_str "1RB0LE_1LC1RB_1RE0LD_1LE1LD_1LB0RF_0RB0RG_---1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33830251). vm_cast_no_check (eq_refl (Some true)). Qed.
