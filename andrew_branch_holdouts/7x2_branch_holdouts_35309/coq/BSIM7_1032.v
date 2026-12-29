(* BSIM7_1032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179014727994 ops=2128999 p=12 *)
Lemma bsim_1032_00 : halts (TM_from_str "1RB1RA_1LC1RE_1LF0LD_1LA---_0RB0RE_0LG1LF_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2129015). vm_cast_no_check (eq_refl (Some true)). Qed.
