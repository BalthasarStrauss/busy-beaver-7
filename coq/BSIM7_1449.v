(* BSIM7_1449.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8936632328825 ops=23570710 p=12 *)
Lemma bsim_1449_00 : halts (TM_from_str "1RB0LA_1RC---_0RD0LG_1LE0RE_1LF0RA_1RD0LG_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23570726). vm_cast_no_check (eq_refl (Some true)). Qed.
