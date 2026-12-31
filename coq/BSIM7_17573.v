(* BSIM7_17573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20072741186195 ops=24800125 p=9 *)
Lemma bsim_17573_00 : halts (TM_from_str "1RB0RF_1RC0LC_1LD1RE_1LB0LD_0RA0RD_1RF0LG_---1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24800141). vm_cast_no_check (eq_refl (Some true)). Qed.
