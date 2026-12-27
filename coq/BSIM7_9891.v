(* BSIM7_9891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76359406646283 ops=43262837 p=12 *)
Lemma bsim_9891_00 : halts (TM_from_str "1RB1RG_1LB1RC_---1RD_0RE0LD_1LF1RE_1LD0RA_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43262853). vm_cast_no_check (eq_refl (Some true)). Qed.
