(* BSIM7_2578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147824025869419 ops=26388519 p=12 *)
Lemma bsim_2578_00 : halts (TM_from_str "1RB0LA_1LC0LF_---1LD_1LE0RF_1LA0LG_0RA1RF_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26388535). vm_cast_no_check (eq_refl (Some true)). Qed.
