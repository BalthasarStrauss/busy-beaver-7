(* BSIM7_4469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88215094291 ops=30727878 p=10 *)
Lemma bsim_4469_00 : halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_1LE0LF_0RC0LG_1RA1RC_---0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30727894). vm_cast_no_check (eq_refl (Some true)). Qed.
