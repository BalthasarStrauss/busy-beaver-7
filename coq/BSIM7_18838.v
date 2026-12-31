(* BSIM7_18838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21741878033833 ops=25115410 p=12 *)
Lemma bsim_18838_00 : halts (TM_from_str "1RB0LF_1LC1RD_0LA1LA_1RE0RD_0RF0RG_0LA0RB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25115426). vm_cast_no_check (eq_refl (Some true)). Qed.
