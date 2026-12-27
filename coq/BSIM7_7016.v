(* BSIM7_7016.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7016) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63851535775311 ops=31533812 p=12 *)
Lemma bsim_7016_00 : halts (TM_from_str "1RB1RF_1RC---_0RD0LF_1LE0LF_1RD0RA_1LG1RE_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31533828). vm_cast_no_check (eq_refl (Some true)). Qed.
