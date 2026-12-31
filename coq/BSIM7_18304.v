(* BSIM7_18304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7879357483004 ops=22532458 p=4 *)
Lemma bsim_18304_00 : halts (TM_from_str "1RB1LD_1RC---_1LA0RE_1LF1RC_1RG1RD_0LE0LD_1RA0RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 22532474). vm_cast_no_check (eq_refl (Some true)). Qed.
