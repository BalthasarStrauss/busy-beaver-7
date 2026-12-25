(* BSIM7_1058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=538755387497376 ops=95142715 p=12 *)
Lemma bsim_1058_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RA_1RE---_1LF0LG_0LA0LE_0RE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 95142731). vm_cast_no_check (eq_refl (Some true)). Qed.
