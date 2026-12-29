(* BSIM7_4715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95893046134 ops=55979773 p=12 *)
Lemma bsim_4715_00 : halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1LG1RD_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55979789). vm_cast_no_check (eq_refl (Some true)). Qed.
