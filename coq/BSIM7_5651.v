(* BSIM7_5651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13862124284607 ops=35640873 p=12 *)
Lemma bsim_5651_00 : halts (TM_from_str "1RB1LF_0RC0LB_1LD0RF_1LE0RE_0LA1LC_0LA0LG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35640889). vm_cast_no_check (eq_refl (Some true)). Qed.
