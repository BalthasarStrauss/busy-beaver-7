(* BSIM7_12934.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41880806285399 ops=41514162 p=8 *)
Lemma bsim_12934_00 : halts (TM_from_str "1RB1LG_1LC1LE_---0LD_1LA0RF_0RF1RE_0LA1RE_1LB0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514178). vm_cast_no_check (eq_refl (Some true)). Qed.
