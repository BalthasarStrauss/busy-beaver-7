(* BSIM7_9900.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9900) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160993109552 ops=43274946 p=12 *)
Lemma bsim_9900_00 : halts (TM_from_str "1RB0LG_1LC0RF_1RG1LD_0RE0RC_---1LF_1RD0RA_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43274962). vm_cast_no_check (eq_refl (Some true)). Qed.
