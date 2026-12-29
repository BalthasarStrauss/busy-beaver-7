(* BSIM7_12848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47908601071 ops=29974434 p=6 *)
Lemma bsim_12848_00 : halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_1RA0RF_0LB1LF_1RD0LA_1LD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29974450). vm_cast_no_check (eq_refl (Some true)). Qed.
