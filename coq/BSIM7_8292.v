(* BSIM7_8292.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8292) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133914091145911 ops=38983888 p=7 *)
Lemma bsim_8292_00 : halts (TM_from_str "1RB0LE_1LC0RG_1LF1LD_1LE0LA_0LB0RD_1LG---_1RB1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 38983904). vm_cast_no_check (eq_refl (Some true)). Qed.
