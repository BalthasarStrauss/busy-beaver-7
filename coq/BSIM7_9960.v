(* BSIM7_9960.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9960) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=235591123981 ops=43511055 p=12 *)
Lemma bsim_9960_00 : halts (TM_from_str "1RB0RC_1LA1RD_1RG1LB_0LF0LE_1RA1LD_1RE0LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43511071). vm_cast_no_check (eq_refl (Some true)). Qed.
