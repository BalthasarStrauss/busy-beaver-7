(* BSIM7_4491.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4491) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=198533052942142 ops=33676235 p=9 *)
Lemma bsim_4491_00 : halts (TM_from_str "1RB1LG_1RC1LE_1LD1RA_1LE1LD_1LA1RF_1LB0LF_---0RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 33676251). vm_cast_no_check (eq_refl (Some true)). Qed.
