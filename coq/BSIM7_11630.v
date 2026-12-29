(* BSIM7_11630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55979425386783 ops=42297755 p=12 *)
Lemma bsim_11630_00 : halts (TM_from_str "1RB0LE_0RC0RE_0LD0RF_1LA---_0LF1LA_1RA1LG_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42297771). vm_cast_no_check (eq_refl (Some true)). Qed.
