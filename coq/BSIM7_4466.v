(* BSIM7_4466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47581933113173 ops=30495175 p=12 *)
Lemma bsim_4466_00 : halts (TM_from_str "1RB1RD_1RC0LD_1LB1RF_1LE0RD_0LA1RG_0RA0RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30495191). vm_cast_no_check (eq_refl (Some true)). Qed.
