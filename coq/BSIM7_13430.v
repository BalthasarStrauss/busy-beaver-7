(* BSIM7_13430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=264157749838333 ops=36633566 p=12 *)
Lemma bsim_13430_00 : halts (TM_from_str "1RB0LD_0RC0RE_0LD---_0LE0LG_1RA0RF_1LG1RA_1LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36633582). vm_cast_no_check (eq_refl (Some true)). Qed.
