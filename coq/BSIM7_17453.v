(* BSIM7_17453.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46829067686 ops=24496572 p=12 *)
Lemma bsim_17453_00 : halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RE0LF_1LA1RD_1LG1RE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24496588). vm_cast_no_check (eq_refl (Some true)). Qed.
