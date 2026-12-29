(* BSIM7_11632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47321308394539 ops=42382843 p=12 *)
Lemma bsim_11632_00 : halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1LE1RC_0LA1RB_0LE0LD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42382859). vm_cast_no_check (eq_refl (Some true)). Qed.
