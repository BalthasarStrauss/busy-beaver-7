(* BSIM7_17976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15197055762157 ops=21050018 p=12 *)
Lemma bsim_17976_00 : halts (TM_from_str "1RB1RA_1RC---_1LD0RD_0RG1LE_1RC1LF_1LE0LF_0LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21050034). vm_cast_no_check (eq_refl (Some true)). Qed.
