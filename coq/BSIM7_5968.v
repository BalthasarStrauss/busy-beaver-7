(* BSIM7_5968.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68871635429 ops=28066152 p=12 *)
Lemma bsim_5968_00 : halts (TM_from_str "1RB1RB_0LC1LB_1LF1LD_1RE0RB_1LA1RD_1RG1LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28066168). vm_cast_no_check (eq_refl (Some true)). Qed.
