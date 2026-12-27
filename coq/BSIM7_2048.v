(* BSIM7_2048.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2048) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80476041107545 ops=29436693 p=12 *)
Lemma bsim_2048_00 : halts (TM_from_str "1RB0LD_0RC1LE_1LD0RG_0LB---_0LF0LE_1RB1LA_0RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29436709). vm_cast_no_check (eq_refl (Some true)). Qed.
