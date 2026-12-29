(* BSIM7_3582.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43774080427 ops=31304245 p=12 *)
Lemma bsim_3582_00 : halts (TM_from_str "1RB---_1RC1RD_1LD0LE_0RB1LC_1LF1RD_1RG0LE_0LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304261). vm_cast_no_check (eq_refl (Some true)). Qed.
