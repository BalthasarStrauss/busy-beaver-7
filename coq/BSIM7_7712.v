(* BSIM7_7712.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28449250290710 ops=28698949 p=12 *)
Lemma bsim_7712_00 : halts (TM_from_str "1RB0RC_0LC0LE_1LE1LD_0LB1LB_1RF0LD_---1RG_0RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28698965). vm_cast_no_check (eq_refl (Some true)). Qed.
