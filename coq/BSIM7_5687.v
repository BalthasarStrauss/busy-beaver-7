(* BSIM7_5687.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30231464131 ops=36030421 p=4 *)
Lemma bsim_5687_00 : halts (TM_from_str "1RB1LF_1LC0RD_0LG0LD_1RE1LE_1RA0LB_---0LC_0LA1RE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36030437). vm_cast_no_check (eq_refl (Some true)). Qed.
