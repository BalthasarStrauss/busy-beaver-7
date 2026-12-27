(* BSIM7_7478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41899698456837 ops=22995560 p=7 *)
Lemma bsim_7478_00 : halts (TM_from_str "1RB1LD_1RC1RF_1LD0RB_1LC1LE_1RA0LE_0RG1RD_1RE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22995576). vm_cast_no_check (eq_refl (Some true)). Qed.
