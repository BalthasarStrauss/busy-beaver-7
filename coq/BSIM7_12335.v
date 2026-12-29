(* BSIM7_12335.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51942057137 ops=29806102 p=12 *)
Lemma bsim_12335_00 : halts (TM_from_str "1RB0LF_0RC0RB_1RD1LE_0LE0RB_0LA1LD_1RB1LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29806118). vm_cast_no_check (eq_refl (Some true)). Qed.
