(* BSIM7_2505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906569338316 ops=17202069 p=12 *)
Lemma bsim_2505_00 : halts (TM_from_str "1RB0RA_1LC0LC_0LD0RD_1RA1LE_1LC1LF_0LE1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17202085). vm_cast_no_check (eq_refl (Some true)). Qed.
