(* BSIM7_6579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=580481759531117 ops=123245157 p=12 *)
Lemma bsim_6579_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE1RG_1LG0LF_0LC---_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 123245173). vm_cast_no_check (eq_refl (Some true)). Qed.
