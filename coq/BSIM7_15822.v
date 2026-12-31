(* BSIM7_15822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15123070890976 ops=27469986 p=12 *)
Lemma bsim_15822_00 : halts (TM_from_str "1RB0LA_0RC0RF_1LB1RD_1RE---_1RC0RA_1LD1LG_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27470002). vm_cast_no_check (eq_refl (Some true)). Qed.
