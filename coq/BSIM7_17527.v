(* BSIM7_17527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57228013365905 ops=24761536 p=12 *)
Lemma bsim_17527_00 : halts (TM_from_str "1RB1RE_1RC1RA_0RD1LG_0LE0RC_1LF---_1RA0LF_1LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24761552). vm_cast_no_check (eq_refl (Some true)). Qed.
