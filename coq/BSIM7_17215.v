(* BSIM7_17215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73454736237775 ops=20265137 p=12 *)
Lemma bsim_17215_00 : halts (TM_from_str "1RB1LF_0RC0LD_0RD1RE_1LD0LE_0LA0RE_0RB1LG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20265153). vm_cast_no_check (eq_refl (Some true)). Qed.
