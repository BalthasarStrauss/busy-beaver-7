(* BSIM7_13976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23806153692993 ops=22521820 p=12 *)
Lemma bsim_13976_00 : halts (TM_from_str "1RB1LC_1LA1LF_1LD0LD_0LE0RE_1RC0LB_---1RG_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22521836). vm_cast_no_check (eq_refl (Some true)). Qed.
