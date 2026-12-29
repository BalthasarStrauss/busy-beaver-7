(* BSIM7_4775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108110302043 ops=59188792 p=12 *)
Lemma bsim_4775_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LG1LF_---1LB_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59188808). vm_cast_no_check (eq_refl (Some true)). Qed.
