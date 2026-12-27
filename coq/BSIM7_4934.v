(* BSIM7_4934.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47891995672204 ops=28948785 p=12 *)
Lemma bsim_4934_00 : halts (TM_from_str "1RB0RF_0RC1LG_1RD0RE_1LE0RA_0LA0LE_0LG---_0LC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28948801). vm_cast_no_check (eq_refl (Some true)). Qed.
