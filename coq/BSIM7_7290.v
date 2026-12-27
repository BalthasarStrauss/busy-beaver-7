(* BSIM7_7290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16347933913474 ops=30278554 p=12 *)
Lemma bsim_7290_00 : halts (TM_from_str "1RB1RD_0LC1RA_1RB1LD_1LC1LE_1LF0RB_---1RG_0LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30278570). vm_cast_no_check (eq_refl (Some true)). Qed.
