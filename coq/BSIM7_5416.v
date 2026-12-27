(* BSIM7_5416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68510753761495 ops=28944083 p=12 *)
Lemma bsim_5416_00 : halts (TM_from_str "1RB1RE_1RC0LF_1LD0RA_1RA0LA_1RF---_1RD1LG_1RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28944099). vm_cast_no_check (eq_refl (Some true)). Qed.
