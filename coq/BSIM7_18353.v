(* BSIM7_18353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63974795909 ops=21815942 p=12 *)
Lemma bsim_18353_00 : halts (TM_from_str "1RB1RF_1LC1LE_0RG0LD_1RA1LD_1LD0RC_1LE0RE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21815958). vm_cast_no_check (eq_refl (Some true)). Qed.
