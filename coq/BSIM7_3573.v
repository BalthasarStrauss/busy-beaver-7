(* BSIM7_3573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19153984715671 ops=34640823 p=12 *)
Lemma bsim_3573_00 : halts (TM_from_str "1RB0RB_1RC1RA_1LD1RB_1LE1LD_0LA1LF_0LD1LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34640839). vm_cast_no_check (eq_refl (Some true)). Qed.
