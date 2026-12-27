(* BSIM7_10275.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10275) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193429165053572 ops=43892251 p=6 *)
Lemma bsim_10275_00 : halts (TM_from_str "1RB0RD_1RC1RC_1LD0RE_0RC1LE_1RA0LF_1LG1LE_0LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43892267). vm_cast_no_check (eq_refl (Some true)). Qed.
