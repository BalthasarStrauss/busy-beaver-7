(* BSIM7_4719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=166422340313 ops=33249241 p=10 *)
Lemma bsim_4719_00 : halts (TM_from_str "1RB0LF_1RC1RG_1LD1RB_1LE0RE_1RF1LC_---0RC_1RD0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33249257). vm_cast_no_check (eq_refl (Some true)). Qed.
