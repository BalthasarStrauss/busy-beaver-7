(* BSIM7_9896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47400972660 ops=43272851 p=12 *)
Lemma bsim_9896_00 : halts (TM_from_str "1RB0LB_1LC1LE_---1LD_0LE1LA_1RF0LE_0RG1RG_1RG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43272867). vm_cast_no_check (eq_refl (Some true)). Qed.
