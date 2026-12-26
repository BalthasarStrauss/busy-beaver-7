(* BSIM7_1752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60385502149456 ops=25850104 p=9 *)
Lemma bsim_1752_00 : halts (TM_from_str "1RB1LA_1RC0RA_1LD0RG_0LF1LE_1LC0LE_1LA1LE_---0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25850120). vm_cast_no_check (eq_refl (Some true)). Qed.
