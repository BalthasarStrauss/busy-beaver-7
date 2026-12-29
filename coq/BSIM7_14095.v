(* BSIM7_14095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100537413553 ops=23614705 p=9 *)
Lemma bsim_14095_00 : halts (TM_from_str "1RB1LA_1LC0RG_1RF1LD_0LE---_0LF1LA_0LB1RF_1RB0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23614721). vm_cast_no_check (eq_refl (Some true)). Qed.
