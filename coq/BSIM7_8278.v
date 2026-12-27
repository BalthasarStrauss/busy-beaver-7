(* BSIM7_8278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136374057571775 ops=38917585 p=10 *)
Lemma bsim_8278_00 : halts (TM_from_str "1RB1LG_1RC1RA_0LD0RB_0RB1LE_1LF0LD_---1LG_0RG0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38917601). vm_cast_no_check (eq_refl (Some true)). Qed.
