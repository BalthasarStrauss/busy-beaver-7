(* BSIM7_1482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72542850125 ops=24048399 p=10 *)
Lemma bsim_1482_00 : halts (TM_from_str "1RB1LF_0RC---_0RD0LA_1LD0LE_0RB0LA_1LB0LG_1RD1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24048415). vm_cast_no_check (eq_refl (Some true)). Qed.
