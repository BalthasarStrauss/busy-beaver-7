(* BSIM7_17169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36991887325975 ops=23907512 p=12 *)
Lemma bsim_17169_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LA1LD_0LE0LF_0RC0LB_1LG1LE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23907528). vm_cast_no_check (eq_refl (Some true)). Qed.
