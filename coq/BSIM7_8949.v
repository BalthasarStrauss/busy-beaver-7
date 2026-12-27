(* BSIM7_8949.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=558266566122829 ops=41168501 p=10 *)
Lemma bsim_8949_00 : halts (TM_from_str "1RB1RD_1RC---_0LA0RG_1LE0LC_1LG0LF_1RE0LE_1LC0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41168517). vm_cast_no_check (eq_refl (Some true)). Qed.
