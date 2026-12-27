(* BSIM7_5491.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5491) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11055826718958 ops=34988435 p=12 *)
Lemma bsim_5491_00 : halts (TM_from_str "1RB0LF_0RC1RD_0RD---_1RE0RF_1RF0RD_1LA1RG_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34988451). vm_cast_no_check (eq_refl (Some true)). Qed.
