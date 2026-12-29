(* BSIM7_14896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28215922182315 ops=26095645 p=12 *)
Lemma bsim_14896_00 : halts (TM_from_str "1RB1LB_1LC0LA_0LD1LA_1LE0LG_1RF1LG_0LA1RE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26095661). vm_cast_no_check (eq_refl (Some true)). Qed.
