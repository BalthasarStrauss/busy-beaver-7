(* BSIM7_2669.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2669) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11896784887 ops=19213832 p=10 *)
Lemma bsim_2669_00 : halts (TM_from_str "1RB1LG_1LC0RA_1RD1LB_---0RE_0LG0RF_1LD0RB_0LA1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 19213848). vm_cast_no_check (eq_refl (Some true)). Qed.
