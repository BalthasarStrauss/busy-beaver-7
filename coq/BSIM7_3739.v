(* BSIM7_3739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112820127261049 ops=29958575 p=12 *)
Lemma bsim_3739_00 : halts (TM_from_str "1RB0LD_1LC0RB_1RG1LD_1RE---_0LG1LF_1LB0LE_0RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29958591). vm_cast_no_check (eq_refl (Some true)). Qed.
