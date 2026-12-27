(* BSIM7_5627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119702984008698 ops=33611109 p=12 *)
Lemma bsim_5627_00 : halts (TM_from_str "1RB0RA_1LC1RA_---1LD_1RE0LA_0LF1LE_1LG1LC_1LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33611125). vm_cast_no_check (eq_refl (Some true)). Qed.
