(* BSIM7_1527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=971496359 ops=2768144 p=8 *)
Lemma bsim_1527_00 : ~ halts (TM_from_str "1RB1RF_1LC0LA_1LF0LD_1LE0LG_0LB0RF_1RE0RF_1LD---") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 2768160). vm_cast_no_check (eq_refl (Some false)). Qed.
