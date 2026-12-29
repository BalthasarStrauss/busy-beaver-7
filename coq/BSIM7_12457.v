(* BSIM7_12457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3552119213743 ops=23847431 p=12 *)
Lemma bsim_12457_00 : halts (TM_from_str "1RB0LF_0RC0RA_1LD0RF_1LE1LF_0LG1RA_0RE1LD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23847447). vm_cast_no_check (eq_refl (Some true)). Qed.
