(* BSIM7_1907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47945389381254 ops=27582564 p=10 *)
Lemma bsim_1907_00 : halts (TM_from_str "1RB0LE_1RC1RF_1RD---_1LA1RG_1LA1LE_0LG0LD_0RD1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27582580). vm_cast_no_check (eq_refl (Some true)). Qed.
