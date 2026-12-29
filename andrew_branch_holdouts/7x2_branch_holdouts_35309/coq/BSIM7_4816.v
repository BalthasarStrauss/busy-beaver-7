(* BSIM7_4816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=4257487830 ops=31089876 p=9 *)
Lemma bsim_4816_00 : ~ halts (TM_from_str "1RB0LG_1LC0RB_1LE1LD_0LC1LB_1RF0LA_0RG0RA_0LF---") c0.
Proof. apply (accel_nonhalts _ 9 (N.to_nat 200000) 31089892). vm_cast_no_check (eq_refl (Some false)). Qed.
