(* BSIM7_5016.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5016) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329698518446187 ops=70668036 p=12 *)
Lemma bsim_5016_00 : halts (TM_from_str "1RB0LA_1RC0RG_0LD0LE_1RE1LA_1LG0RF_1RD1RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668052). vm_cast_no_check (eq_refl (Some true)). Qed.
