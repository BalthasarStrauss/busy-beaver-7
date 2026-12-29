(* BSIM7_15293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67906852939517 ops=20820828 p=12 *)
Lemma bsim_15293_00 : halts (TM_from_str "1RB1LC_0RC0RB_1LD0LF_0LE1LA_1LA0LD_0RE1LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20820844). vm_cast_no_check (eq_refl (Some true)). Qed.
