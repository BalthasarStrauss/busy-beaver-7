(* BSIM7_6218.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25626584045 ops=105044763 p=12 *)
Lemma bsim_6218_00 : halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_0LE0LD_1RA1RG_1RE---_0RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 105044779). vm_cast_no_check (eq_refl (Some true)). Qed.
