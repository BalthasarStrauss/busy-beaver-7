(* BSIM7_7238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22591336058 ops=22906113 p=12 *)
Lemma bsim_7238_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1LE0LG_1RF1LA_0RA0LB_0RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22906129). vm_cast_no_check (eq_refl (Some true)). Qed.
