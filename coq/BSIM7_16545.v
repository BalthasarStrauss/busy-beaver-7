(* BSIM7_16545.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43592354265 ops=22269357 p=12 *)
Lemma bsim_16545_00 : halts (TM_from_str "1RB0LE_0LC1RA_1LF1LD_1RB1LC_1RG1RC_---0LA_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22269373). vm_cast_no_check (eq_refl (Some true)). Qed.
