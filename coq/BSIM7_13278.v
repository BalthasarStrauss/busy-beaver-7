(* BSIM7_13278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47535792678 ops=41319588 p=12 *)
Lemma bsim_13278_00 : halts (TM_from_str "1RB---_0LC0RC_1LD0RD_1LE0LF_0LF1LF_1RA1LG_1RG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41319604). vm_cast_no_check (eq_refl (Some true)). Qed.
