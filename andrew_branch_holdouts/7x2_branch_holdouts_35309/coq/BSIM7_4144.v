(* BSIM7_4144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55118842556 ops=45392427 p=9 *)
Lemma bsim_4144_00 : halts (TM_from_str "1RB---_0RC1LB_1LD1LG_1LE0RG_0RA0LF_1RF0LB_1RD1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 45392443). vm_cast_no_check (eq_refl (Some true)). Qed.
