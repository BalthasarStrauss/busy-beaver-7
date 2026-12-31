(* BSIM7_16636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82764016753 ops=22536556 p=12 *)
Lemma bsim_16636_00 : halts (TM_from_str "1RB1LE_0RC1RB_0RD0RG_1LE0RA_1LF0LB_0LA1LD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22536572). vm_cast_no_check (eq_refl (Some true)). Qed.
