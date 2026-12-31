(* BSIM7_15726.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55362081985 ops=27235587 p=12 *)
Lemma bsim_15726_00 : halts (TM_from_str "1RB0LF_0RC---_1RD1RD_1LE1RG_0LA1LE_1RG0LA_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27235603). vm_cast_no_check (eq_refl (Some true)). Qed.
