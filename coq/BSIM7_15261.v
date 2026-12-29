(* BSIM7_15261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61533136617 ops=26317103 p=12 *)
Lemma bsim_15261_00 : halts (TM_from_str "1RB0RE_1LC1RA_---1RD_0RC0RE_1LE1LF_0LG1LF_1RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26317119). vm_cast_no_check (eq_refl (Some true)). Qed.
