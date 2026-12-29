(* BSIM7_13651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178069691824 ops=21866982 p=8 *)
Lemma bsim_13651_00 : halts (TM_from_str "1RB1LG_0RC0RA_1LD1RE_0LE0LB_0RF0LD_1RA0RF_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21866998). vm_cast_no_check (eq_refl (Some true)). Qed.
