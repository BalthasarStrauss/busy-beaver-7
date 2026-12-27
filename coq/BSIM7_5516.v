(* BSIM7_5516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18664540414744 ops=35371187 p=4 *)
Lemma bsim_5516_00 : halts (TM_from_str "1RB0RF_1LC1RD_1RD0LB_1LG0RE_1RA1RB_1LA1RG_---1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 35371203). vm_cast_no_check (eq_refl (Some true)). Qed.
