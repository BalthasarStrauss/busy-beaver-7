(* BSIM7_14981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17271836884475 ops=26084715 p=12 *)
Lemma bsim_14981_00 : halts (TM_from_str "1RB0RA_0RC0RA_1LD1LC_1LE0LC_1RF0LF_0LB0LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26084731). vm_cast_no_check (eq_refl (Some true)). Qed.
