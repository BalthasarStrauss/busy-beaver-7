(* BSIM7_4214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724199961 ops=48019554 p=12 *)
Lemma bsim_4214_00 : halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1LG1RD_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
