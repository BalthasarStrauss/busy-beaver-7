(* BSIM7_16289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43764157218 ops=21118421 p=12 *)
Lemma bsim_16289_00 : halts (TM_from_str "1RB0LE_1LC1RC_1RE1LD_1LA1RD_1LG1LF_---0RA_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21118437). vm_cast_no_check (eq_refl (Some true)). Qed.
