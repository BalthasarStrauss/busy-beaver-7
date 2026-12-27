(* BSIM7_4457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79164925283969 ops=28819055 p=10 *)
Lemma bsim_4457_00 : halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_1LE1LC_1LF0LD_1RA---_1LA1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28819071). vm_cast_no_check (eq_refl (Some true)). Qed.
