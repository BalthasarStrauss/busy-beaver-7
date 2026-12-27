(* BSIM7_9243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43512541578778 ops=41514163 p=8 *)
Lemma bsim_9243_00 : halts (TM_from_str "1RB1LA_0RC1LF_1RD1LE_1LE1RG_0RF1RA_---0LA_1RE0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514179). vm_cast_no_check (eq_refl (Some true)). Qed.
